# Archive format and checks

All archive files are plain ASCII JSON. Each JSON file is at most 599,999 bytes.
Floating point numbers, nonfinite constants, duplicate object keys and integer
tokens longer than 300 decimal digits are rejected. Booleans are rejected where
integers are required. No compressed files, path references or subdirectories
are part of the format. The manifest and support lists are beside the Python
scripts; all part names are consecutive `part-0001.json`, `part-0002.json`, etc.

## Ordered supports

`universal.json` is the fixed ordered list of 715 supports and `three.json` is the
fixed ordered list of 32 supports. Their SHA-256 digests, covering their exact
published bytes, are:

| File | SHA-256 |
| --- | --- |
| `universal.json` | `7824f29b312015f1fe95da8da110e0973128e80ce06ec9f6ce88e1ecacad7a87` |
| `three.json` | `fed8a260446af927ed4e61e561cbedb6ac0d6631e0a36a386f8f0d8b90889548` |

Support indices 0 through 714 come from the first list, 715 through 746 from the
second, and support 747 is `[7,24,32]`. These orientations determine certificate
row numbering. Every support is a list of three to five six-bit masks. Reordering
or replacing a list by equivalent support orientations is rejected.

## Manifest and parts

The manifest has exactly these four fields:

```text
{"version":1,"values":N,"trees":[[support,node_count,tree_sha256],...],
 "parts":[[filename,byte_count,file_sha256,kind,start,count],...]}
```

The tree inventory has exactly 748 entries with consecutive indices 0 through
747. Every node count is positive, odd and at most 100,000. Digests are lowercase
64-character hexadecimal SHA-256 values. The part inventory has 1 through 4,096
entries; dictionary parts precede tree parts. Each kind's extents start at zero
and are consecutive, positive and nonoverlapping. Their totals must equal `N`
and the sum of all declared tree node counts, respectively.

Each part is `[1,kind,start,data]`, with its header checked against the manifest.
Kind 0 contains differences between globally sorted distinct integer multiplier
values. The first difference is the first value itself, which may be negative
or zero; all subsequent differences are positive, including across part
boundaries. There are at most 2,000,000 values. Each decoded value has at most
256 decimal digits excluding its sign.

Kind 1 contains fragments `[support,node_offset,nodes]`. Here `start` and `count`
refer to the global preorder node sequence. Fragment supports must occur in
consecutive inventory order; each fragment offset must equal the number of
nodes already decoded for that support. Fragments may cross part boundaries.
Every declared node must occur exactly once.

## Tree and sparse multiplier encoding

An encoded node is one of:

```text
[0,i,j]                 branch, then its two child subtrees in preorder
[1,code,...]            rounded leaf, scale 10^16
[2,scale,code,...]      exact leaf, positive integer scale
```

A branch requires `0 <= i < j < number_of_support_rows`. A tree must have exactly
two children at each branch, no trailing nodes and at most 64 branch levels.
Exact scales have at most 256 decimal digits. A leaf has at most 4,097 sparse
entries, with distinct row indices in 0 through 4,096; arithmetic replay enforces
the smaller actual row range for its support.

For a sparse pair `[row,value]`, let `d` be `row` minus the previous row (initially
zero for each leaf), and let `r` be the zero-based index of `value` in the global
dictionary of size `N`. The encoded nonnegative integer is:

```text
zigzag(d) = 2*d if d >= 0, otherwise -2*d-1
code = N*zigzag(d) + r
```

Division by `N` recovers the row delta and dictionary reference. The encoding
preserves sparse pair order, signed values, explicit zeros, branch orientation
and exact scales. A nonempty sparse leaf requires a nonempty dictionary.

Decoded trees use the original JSON value representation: rounded leaves are
lists of `[row,value]` pairs, exact leaves are `{"exact":[scale,entries]}`, and
branches are `{"e":[i,j],"children":[left,right]}`. The tree digest covers ASCII
JSON with sorted object keys, no optional spaces and one trailing newline. This
canonical JSON is limited to 64 MiB per tree, with the bound enforced as nodes
are decoded. File digests cover exact published
bytes. Whitespace, original object key order and compressed source bytes are
not represented by the tree digest.

## Arithmetic and cover acceptance

The certificate library reconstructs role multiplicities from the six columns,
local polynomial and submodularity rows, and the normalization row. It rejects
invalid or repeated sparse rows and disallowed negative multipliers. Branches
replace one endpoint at a time by the primitive integer midpoint, preserving
both children. At every leaf it forms the integer residual polynomial and uses
the fixed bound 610,000 to compute its loss. A rounded leaf requires its margin
to be strictly greater than the computed loss; an exact leaf requires zero
loss. Every leaf of every tree is checked, and its leaf count must agree with
the full binary tree's declared node count.

The cover library always checks all three row counts 3, 4 and 5. For each
supplied support it checks six-bit rows, nonconstant columns, the antichain
condition, exact affine rank after each coordinate deletion, and uniqueness
under row and column permutations. It enumerates canonical column-multiset
orbits up to six columns, compares each level with an independent Burnside
count, and checks the total orbit mass against the binomial multiset count.
After filtering by antichain and deletion rank, each required orbit must match
exactly one supplied support. No missing or extra orbit is accepted.

Only after all decoding, arithmetic, cover and final file-integrity checks
succeed does the command print acceptance. Certificate replay streams trees while retaining the multiplier dictionary;
cover enumeration has its own memory and running-time requirements. The checker
only reads files and prints its result.

## Equality checks

The first 747 trees must use only strict inequalities. The last support is
`[7,24,32]`. Its seven leaves must all be exact. The checker reuses the
tree to compute the contact ranks in the [equality proof](EQUALITY.md).
A path digit 0 replaces the first endpoint of the listed edge by its
midpoint, and a digit 1 replaces the second.
