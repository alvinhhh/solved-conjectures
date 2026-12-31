"""Strict, read-only decoding of the complete certificate archive."""
import hashlib
import json
from pathlib import Path
import re
import stat

VERSION = 1
SUPPORT_COUNT = 748
FILE_LIMIT = 599999
TREE_LIMIT = 64 * 1024**2
MAX_VALUES = 2000000
MAX_NODES = 100000
MAX_ROW = 4096
PUBLIC_FILES = frozenset({
    "verify.py", "reader.py", "cover_verify.py", "certificate_verify.py",
    "README.md", "PROOF.md", "GEOMETRY.md", "FORMAT.md", "SHARP.md", "REPLAY.md", "EQUALITY.md",
})
LISTS = {
    "universal.json": "7824f29b312015f1fe95da8da110e0973128e80ce06ec9f6ce88e1ecacad7a87",
    "three.json": "fed8a260446af927ed4e61e561cbedb6ac0d6631e0a36a386f8f0d8b90889548",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def dumps(value):
    return (json.dumps(value, separators=(",", ":"), sort_keys=True,
                       ensure_ascii=True) + "\n").encode("ascii")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def decode(data):
    def integer(token):
        require(len(token.lstrip("-")) <= 300, "oversized integer")
        return int(token)

    def reject(token):
        raise ValueError("noninteger JSON number")

    def unique(entries):
        result = dict(entries)
        require(len(result) == len(entries), "duplicate JSON key")
        return result

    return json.loads(data.decode("ascii"), parse_int=integer,
                      parse_float=reject, parse_constant=reject,
                      object_pairs_hook=unique)


def read_bytes(path, limit=FILE_LIMIT):
    path = Path(path)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode), "expected regular file: " + path.name)
    require(before.st_size <= limit, "oversized file: " + path.name)
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    after = path.lstat()
    require((before.st_dev, before.st_ino, before.st_size,
             before.st_mtime_ns, before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_size,
             after.st_mtime_ns, after.st_ctime_ns),
            "file changed while reading: " + path.name)
    require(len(data) == before.st_size and len(data) <= limit,
            "wrong file size: " + path.name)
    return data


def natural(value, maximum, reason):
    require(type(value) is int and 0 <= value <= maximum, reason)
    return value


def is_sha(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value) is not None


def read_supports(directory):
    lists = []
    for name, expected in LISTS.items():
        data = read_bytes(Path(directory) / name, 65536)
        require(digest(data) == expected, "wrong support list or order: " + name)
        lists.append(decode(data))
    large, small = lists
    require(type(large) is list and len(large) == 715 and
            type(small) is list and len(small) == 32, "invalid support lists")
    families = large + small + [[7, 24, 32]]
    require(all(type(rows) is list and 3 <= len(rows) <= 5 and
                all(type(row) is int and 0 < row < 63 for row in rows)
                for rows in families), "invalid support masks")
    require(len({tuple(sorted(rows)) for rows in families}) == SUPPORT_COUNT,
            "duplicate support")
    return families


def unpack_node(node, values, size):
    require(type(node) is list and bool(node) and type(node[0]) is int,
            "invalid encoded node")
    tag = node[0]
    if tag == 0:
        require(len(node) == 3 and all(type(v) is int for v in node[1:]) and
                0 <= node[1] < node[2] < size, "invalid branch edge")
        return node
    require(tag in (1, 2), "unknown node tag")
    prefix = 1 if tag == 1 else 2
    require(prefix <= len(node) <= prefix + MAX_ROW + 1,
            "invalid leaf length")
    if tag == 2:
        require(type(node[1]) is int and node[1] > 0 and
                len(str(node[1])) <= 256, "invalid exact scale")
    entries, previous, seen = [], 0, set()
    for code in node[prefix:]:
        require(type(code) is int and code >= 0 and bool(values),
                "invalid multiplier code")
        delta, reference = divmod(code, len(values))
        previous += delta // 2 if delta % 2 == 0 else -(delta // 2) - 1
        natural(previous, MAX_ROW, "invalid decoded row index")
        require(previous not in seen, "duplicate row index")
        seen.add(previous)
        entries.append([previous, values[reference]])
    return node[:prefix] + [entries]


def inflate(nodes):
    position = 0

    def visit(depth):
        nonlocal position
        require(depth <= 64 and position < len(nodes), "incomplete or deep tree")
        node = nodes[position]
        position += 1
        if node[0] == 0:
            return {"e": node[1:], "children": [visit(depth + 1), visit(depth + 1)]}
        if node[0] == 1:
            return node[1]
        return {"exact": node[1:]}

    tree = visit(0)
    require(position == len(nodes), "trailing tree nodes")
    return tree


class Archive:
    def __init__(self, directory):
        self.directory = Path(directory)
        require(self.directory.is_dir() and not self.directory.is_symlink(),
                "expected archive directory")
        self.families = read_supports(self.directory)
        raw = read_bytes(self.directory / "manifest.json")
        manifest = decode(raw)
        require(type(manifest) is dict and
                set(manifest) == {"version", "values", "trees", "parts"},
                "invalid manifest")
        require(type(manifest["version"]) is int and manifest["version"] == VERSION,
                "unsupported archive version")
        self.value_count = natural(manifest["values"], MAX_VALUES, "bad value count")
        inventory = manifest["trees"]
        require(type(inventory) is list and len(inventory) == SUPPORT_COUNT,
                "incomplete inventory: expected all 748 supports")
        self.inventory = []
        for index, row in enumerate(inventory):
            require(type(row) is list and len(row) == 3, "invalid tree record")
            support, count, sha = row
            require(type(support) is int and support == index,
                    "missing, duplicate or unordered support index")
            natural(count, MAX_NODES, "bad node count")
            require(count > 0 and count % 2 == 1 and is_sha(sha),
                    "invalid tree node count or digest")
            self.inventory.append((count, sha))
        self.node_count = sum(count for count, _ in self.inventory)
        require(type(manifest["parts"]) is list and
                0 < len(manifest["parts"]) <= 4096, "invalid part inventory")
        self.parts = manifest["parts"]
        self.files = {name: (None, sha) for name, sha in LISTS.items()}
        self.files["manifest.json"] = (len(raw), digest(raw))
        extents, phase = [0, 0], 0
        for number, row in enumerate(self.parts, 1):
            require(type(row) is list and len(row) == 6, "invalid part record")
            name, size, sha, kind, start, count = row
            require(type(name) is str and name == f"part-{number:04d}.json" and
                    is_sha(sha), "invalid part name or digest")
            natural(size, FILE_LIMIT, "bad part size")
            natural(kind, 1, "bad part kind")
            natural(start, SUPPORT_COUNT * MAX_NODES, "bad part offset")
            natural(count, SUPPORT_COUNT * MAX_NODES, "bad part count")
            require(size > 0 and kind >= phase and start == extents[kind] and count > 0,
                    "overlapping or missing part extent")
            phase = kind
            extents[kind] += count
            self.files[name] = (size, sha)
        require(extents == [self.value_count, self.node_count],
                "incomplete part inventory")
        self.check_files()

    def check_files(self):
        expected = set(self.files) | PUBLIC_FILES
        require({p.name for p in self.directory.iterdir()} == expected,
                "unexpected or missing archive file")
        for name in expected:
            require(stat.S_ISREG((self.directory / name).lstat().st_mode),
                    "expected regular file: " + name)
        for name, (size, sha) in self.files.items():
            data = read_bytes(self.directory / name)
            require((size is None or len(data) == size) and digest(data) == sha,
                    "wrong file size or digest: " + name)

    def trees(self):
        values, nodes, current, tree_bytes = [], [], 0, 1
        for name, size, sha, kind, start, count in self.parts:
            raw = read_bytes(self.directory / name)
            require(len(raw) == size and digest(raw) == sha, "part changed: " + name)
            part = decode(raw)
            require(type(part) is list and len(part) == 4 and
                    all(type(v) is int for v in part[:3]) and
                    part[:3] == [VERSION, kind, start] and type(part[3]) is list,
                    "invalid part header")
            if kind == 0:
                require(len(values) == start and len(part[3]) == count,
                        "wrong dictionary extent")
                for delta in part[3]:
                    require(type(delta) is int and (not values or delta > 0),
                            "invalid dictionary difference")
                    value = (values[-1] if values else 0) + delta
                    require(len(str(abs(value))) <= 256, "oversized dictionary value")
                    values.append(value)
            else:
                require(len(values) == self.value_count, "dictionary is incomplete")
                found = 0
                for fragment in part[3]:
                    require(type(fragment) is list and len(fragment) == 3,
                            "invalid tree fragment")
                    index, offset, encoded = fragment
                    require(type(index) is int and index == current and
                            current < SUPPORT_COUNT, "unexpected tree fragment support")
                    natural(offset, MAX_NODES, "bad fragment offset")
                    require(offset == len(nodes) and type(encoded) is list and
                            bool(encoded), "overlapping or missing tree fragment")
                    tree_count, tree_sha = self.inventory[current]
                    require(len(nodes) + len(encoded) <= tree_count, "too many tree nodes")
                    for node in encoded:
                        decoded = unpack_node(node, values, len(self.families[current]))
                        if decoded[0] == 0:
                            shell = {"e": decoded[1:], "children": [None, None]}
                            tree_bytes += len(dumps(shell)) - 1 - 8
                        elif decoded[0] == 1:
                            tree_bytes += len(dumps(decoded[1])) - 1
                        else:
                            tree_bytes += len(dumps({"exact": decoded[1:]})) - 1
                        require(tree_bytes <= TREE_LIMIT, "oversized decoded tree")
                        nodes.append(decoded)
                    found += len(encoded)
                    require(found <= count, "too many nodes in part")
                    if len(nodes) == tree_count:
                        tree = inflate(nodes)
                        data = dumps(tree)
                        require(len(data) == tree_bytes, "decoded tree size mismatch")
                        require(digest(data) == tree_sha, "decoded tree digest mismatch")
                        yield current, tree
                        current += 1
                        nodes = []
                        tree_bytes = 1
                require(found == count, "wrong tree extent")
        require(len(values) == self.value_count, "missing dictionary values")
        require(current == SUPPORT_COUNT and not nodes, "missing tree nodes")

    def verify(self, certificate_checker, cover_checker):
        leaves = exact = checked = 0
        least = None
        for index, tree in self.trees():
            result = certificate_checker(self.families[index]).check(tree)
            require(len(result) == (self.inventory[index][0] + 1) // 2,
                    "certificate leaf count mismatch")
            if index == SUPPORT_COUNT - 1:
                require(self.families[index] == [7, 24, 32] and result == [None] * 7,
                        "wrong equality support or exact tree")
            else:
                require(None not in result, "expected strict exclusion")
            checked += 1
            leaves += len(result)
            exact += result.count(None)
            for margin in result:
                if margin is not None:
                    least = margin if least is None else min(least, margin)
        require(checked == SUPPORT_COUNT, "incomplete certificate replay")
        cover = cover_checker(self.families)
        require(type(cover) is dict and cover.get("verified") is True and
                cover.get("total_supports") == SUPPORT_COUNT and
                set(cover.get("by_rows", {})) == {"3", "4", "5"},
                "incomplete support cover")
        self.check_files()
        return {"verified": True, "supports": checked, "nodes": self.node_count,
                "leaves": leaves, "exact_leaves": exact,
                "rounded_leaves": leaves - exact, "min_rounded_margin": least,
                "parts": len(self.parts), "values": self.value_count,
                "cover": cover}
