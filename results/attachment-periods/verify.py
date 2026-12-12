"""Check the printed certificate by computing Grundy values on actual trees."""
from functools import cache
from pathlib import Path
import re


def require(condition, where):
    if not condition:
        raise ValueError(where)


def cut_game(arms):
    # Every nontrivial connected bipartition of a tree cuts exactly one edge.
    # Store the component below each edge, and restrict it to the current
    # vertex set when the game has already deleted vertices.
    below = []
    root = 1
    vertices = root
    rays = []
    for length in arms:
        ray = [0]
        for _ in range(length):
            vertex = vertices + 1
            vertices |= vertex
            ray.append(ray[-1] | vertex)
        below.extend(ray[-1] ^ prefix for prefix in ray[:-1])
        rays.append(ray)

    @cache
    def value(s):
        if not s:
            return 0
        options = {0} if s.bit_count() in (1, 4, 5) else set()
        for block in below:
            x = s & block
            y = s ^ x
            if x and y:
                if x.bit_count() in (1, 4, 5):
                    options.add(value(y))
                if y.bit_count() in (1, 4, 5):
                    options.add(value(x))
        return next(m for m in range(len(options) + 1) if m not in options)

    def lookup(*lengths):
        require(len(lengths) == len(rays), lengths)
        return value(root + sum(ray[j] for ray, j in zip(rays, lengths)))

    return lookup, value


def main():
    here = Path(__file__).resolve().parent
    text = (here / "PROOF.md").read_text(encoding="utf-8")
    words = {(int(i), int(j)): word for i, j, word in
             re.findall(r"\$\((\d),(\d)\)\$ \| `(\d{16})`", text)}
    require(set(words) == {(i, j) for j in range(5) for i in range(j + 1)}, "table")
    path = "01012323"
    require(f"`{path}`" in text and words[4, 4] == "1012023013123204", "main words")
    lean = (here.parents[1] / "lean" / "Periods.lean").read_text(encoding="utf-8")
    digits = {(int(i), int(j)): word.zfill(16)[::-1] for i, j, word in
              re.findall(r"^  \| (\d), (\d) => (\d{12,})$", lean, re.M)}
    require(len(digits) == 25, "ordered Lean table")

    _, path_value = cut_game([28])
    for n in range(30):
        require(path_value((1 << n) - 1) == int(path[n % 8]), ("path", n))
    star, _ = cut_game([4, 4, 20])
    for i in range(5):
        for j in range(5):
            word = words[min(i, j), max(i, j)]
            require(digits[i, j] == word, ("transcription", i, j))
            for k in range(21):
                require(star(i, j, k) == int(word[k % 16]), (i, j, k))
    for word in (path, words[4, 4]):
        require(all(word[d:] + word[:d] != word for d in range(1, len(word))), word)
    print("30 path values and 525 star values agree. Both cyclic words are primitive.")
    print("All 25 ordered Lean rows match the printed certificate.")


if __name__ == "__main__":
    main()
