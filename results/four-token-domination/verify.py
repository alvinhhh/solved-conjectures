#!/usr/bin/env python3
"""Reproduce the F_4(K_{2,9}) computations offline, one program at a time.

Place this file beside code/ and data/. Use Python 3.8+ and a GCC-compatible
cc with unsigned __int128. Set CC to change the compiler. The default skips
the exhaustive nine-point inner search. Use --full for the entire proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
SOURCE_SHA256 = {
    "code/inner.c": "7d3b6510f10dfd9295c148f7a1cd3fdd7adeb2aa18ab063ae05e4147b1396ead",
    "code/outer.c": "16b4f699e255694858ba1021051afaba557bd017a175944ee035ab36599249c6",
    "code/positive_trace.c": "285852c7e7b4966578b7a348ec4bb4ff18a9c743feb3ef58b6529c5beda0be82",
    "code/positive_witness.py": "1936ee296c76a4554d3a42e7c7ae0d5f51215d7534da01482a41b6df3e73cb74",
    "code/small.c": "8f64a4cd3132a0f30b7a2afb0eeb3c9c5a28ca41e489635ec0a86785b27db068",
    "code/verify_witness.py": "b4496957e2b5fb571d52582ebf04cc461983c5afee9e8302b72db3503941490c",
    "data/witness45.json": "7f1205728cd8f5075c6f203ad329d69d39d0fe7a36e34a55d3e457d42abe067a",
}


class Failure(Exception):
    pass


def stage(work):
    # Copy only the bytes we checked. No build products or local headers from
    # the caller's working directory are required.
    for name, expected in SOURCE_SHA256.items():
        path = ROOT / name
        if not path.is_file():
            raise Failure("missing regular file: " + name)
        data = path.read_bytes()
        actual = hashlib.sha256(data).hexdigest()
        if actual != expected:
            raise Failure(f"{name}: SHA-256 {actual}, expected {expected}")
        target = work / name
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(data)
    print(f"Checked {len(SOURCE_SHA256)} source and data hashes.", flush=True)


def witness_triples(work):
    # Check the witness shape explicitly even under python -OO.
    # Derive the exact input to the C control directly from the witness.
    rows = json.loads((work / "data/witness45.json").read_bytes())
    labels = set("012345678ab")
    if (type(rows) is not list or len(rows) != 45 or
            any(type(row) is not list or len(row) != 4 or
                not all(type(v) is str and v in labels for v in row) or
                len(set(row)) != 4 for row in rows)):
        raise Failure("expected 45 four-element subsets of 0..8,a,b")
    chosen = {frozenset(row) for row in rows}
    if len(chosen) != 45:
        raise Failure("duplicate witness vertex")
    triples = {tuple(sorted(row - {"a", "b"})) for row in chosen
               if len(row & {"a", "b"}) == 1}
    if len(triples) != 28:
        raise Failure("expected 28 distinct triples")
    ordered = sorted(triples, key=lambda t: t[::-1])
    return "".join(" ".join(t) + "\n" for t in ordered).encode("ascii")


def compare(label, actual, expected):
    # The programs write text using native newlines. Keep every space, line
    # and final newline, including the trailing space in the deletion trace.
    if os.linesep == "\r\n":
        expected = expected.replace(b"\n", b"\r\n")
    if actual != expected:
        offset = next((i for i, (a, b) in enumerate(zip(actual, expected))
                       if a != b), min(len(actual), len(expected)))
        line = expected.count(b"\n", 0, offset) + 1
        raise Failure(f"{label}: mismatch at line {line}, byte {offset + 1}\n"
                      f"expected {expected[offset:offset + 90]!r}\n"
                      f"received {actual[offset:offset + 90]!r}")


def reproduce(work, full):
    stage(work)
    triples = witness_triples(work)
    env = dict(os.environ, LC_ALL="C")
    compiler = os.environ.get("CC") or "cc"
    cc = [compiler] if Path(compiler).is_file() else shlex.split(compiler)
    if not cc or not cc[0]:
        raise Failure("empty compiler command")
    if os.path.dirname(cc[0]):
        cc[0] = os.path.abspath(cc[0])
    cc += ["-std=c11", "-O2"]

    def run(command, data=b""):
        # Compiler diagnostics and inner progress go to the terminal.
        return subprocess.run(command, input=data, cwd=work, env=env,
                              stdout=subprocess.PIPE, check=True).stdout

    def python(name, *args):
        output = run([sys.executable, "-I", "-B", "-S", "code/" + name + ".py",
                      *args])
        compare(name, output, EXPECTED[name])

    def compiled(name, *args):
        print(f"Running {name} ...", flush=True)
        binary = work / (name + (".exe" if os.name == "nt" else ""))
        # positive_trace includes inner.c with main renamed and never calls
        # the renamed function, whose implicit return would trigger a warning.
        flags = ["-Wno-return-type"] if name == "positive_trace" else []
        run(cc + flags + ["-o", str(binary), "code/" + name + ".c"])
        compare(name, run([str(binary), *args]), EXPECTED[name])

    python("verify_witness")
    python("positive_witness", "triples")
    compare("positive_witness triples", (work / "triples").read_bytes(), triples)
    print("Witness dominates all 330 vertices. Checked the 28 trace triples.",
          flush=True)

    # The programs use fixed byte counts for allocation and 64-bit halves
    # for popcounts. Refuse incompatible compiler layouts before running them.
    run(cc + ["-x", "c", "-fsyntax-only", "-"], b"""
#include <limits.h>
#if CHAR_BIT != 8 || UINT_MAX != 4294967295U || ULLONG_MAX != 18446744073709551615ULL
#error Unsupported integer widths
#endif
typedef char widths[(sizeof(int) == 4 && sizeof(unsigned long long) == 8 &&
                     sizeof(unsigned __int128) == 16) ? 1 : -1];
""")
    compiled("outer")
    print("Outer search matched all 14 edge counts and both survivors.", flush=True)
    compiled("small")
    print("Class lists, incidence counts and 7- and 8-point controls matched.",
          flush=True)
    compiled("positive_trace", "triples")
    print("The 45-set passed along all four eligible deletion routes.", flush=True)
    if full:
        compiled("inner", "44")


# Exact stdout, including the complete inner histogram and positive trace.
EXPECTED = {
    "verify_witness": (
        b"vertices 330; witness size 45; members with 0,1,2 of a,b: [6, 28, 11]; "
        b"undominated 0\nPASS\n"
    ),
    "positive_witness": b"""vertices 330 size 45 undominated [] closed-nbhd multiplicities {1: 211, 2: 86, 3: 18, 4: 13, 5: 2}
D0,Da,Db,D2 6 13 15 11 Da&Db 0 u 28 N 6 F0<=D0 True
5N+12u 366 residual |R| 62 b 11 witness own cover size 11 uncovered by it 0
U hex 89212491360c12c106259
""",
    "outer": b"""g=0 graphs=1 qmax=22 survivors=0 nodes=1
  SURVIVOR g=1 qmax=21 i3=77 i4=105 tau(q-1)ok=0 edges 01
g=1 graphs=1 qmax=21 survivors=1 nodes=29
g=2 graphs=2 qmax=19 survivors=0 nodes=2
g=3 graphs=5 qmax=17 survivors=0 nodes=5
g=4 graphs=11 qmax=15 survivors=0 nodes=11
g=5 graphs=25 qmax=14 survivors=0 nodes=25
  SURVIVOR g=6 qmax=12 i3=44 i4=24 tau(q-1)ok=0 edges 01 02 12 56 47 38
g=6 graphs=63 qmax=12 survivors=1 nodes=76
g=7 graphs=148 qmax=10 survivors=0 nodes=148
g=8 graphs=345 qmax=9 survivors=0 nodes=345
g=9 graphs=771 qmax=7 survivors=0 nodes=771
g=10 graphs=1637 qmax=5 survivors=0 nodes=1637
g=11 graphs=3252 qmax=3 survivors=0 nodes=3252
g=12 graphs=5995 qmax=2 survivors=0 nodes=5995
g=13 graphs=10120 qmax=0 survivors=0 nodes=10120
""",
    "small": b"""6pt f<=13 classes 33
7pt f<=24 classes 444 labelled(orbits) 1595925 labelled(direct DFS) 1595925
8pt f<=40 classes 5010 labelled 168464800; incidence 971714520 vs 971714520
  f8=39: 124 classes
  f8=40: 4886 classes
m=7 total 18: tested 444 solutions 0 nodes 2559
SOL n=7 tot=19 u=10 N=4 U=0000000400d38203
SOL n=7 tot=19 u=9 N=6 U=0000000602140581
SOL n=7 tot=19 u=9 N=6 U=00000001118b0003
SOL n=7 tot=19 u=10 N=4 U=000000004aac040c
SOL n=7 tot=19 u=9 N=5 U=0000000060648112
m=7 total 19: tested 444 solutions 7 nodes 108542
m=8 total 29: tested 5010 solutions 0 nodes 89124
SOL n=8 tot=30 u=17 N=5 U=00b2070c00c07a10
SOL n=8 tot=30 u=17 N=6 U=00a10a121843840e
SOL n=8 tot=30 u=17 N=6 U=00a0921128406662
SOL n=8 tot=30 u=18 N=4 U=004041496929086a
SOL n=8 tot=30 u=18 N=4 U=009600b02925a610
m=8 total 30: tested 5010 solutions 18 nodes 3736053
""",
    "inner": b"""6pt f<=13 classes 33
7pt f<=24 classes 444 labelled(orbits) 1595925 labelled(direct DFS) 1595925
8pt f<=40 classes 5010 labelled 168464800; incidence 971714520 vs 971714520
  f8=39: 124 classes
  f8=40: 4886 classes
9pt 5N+12u<=368: extensions 8212715; classes needing cover search 273925; extensions with budget>=0 at 44: 8198425; cover nodes 20240605, SOLUTIONS 0
  u=18 N=30: 28
  u=19 N=27: 276
  u=19 N=28: 3925
  u=20 N=23: 3
  u=20 N=24: 483
  u=20 N=25: 10061
  u=21 N=21: 297
  u=21 N=22: 11652
  u=21 N=23: 173746
  u=22 N=18: 48
  u=22 N=19: 5156
  u=22 N=20: 144683
  u=23 N=15: 12
  u=23 N=16: 551
  u=23 N=17: 45401
  u=23 N=18: 1056720
  u=24 N=13: 92
  u=24 N=14: 3491
  u=24 N=15: 228344
  u=24 N=16: 4633101
  u=25 N=11: 353
  u=25 N=12: 13018
  u=25 N=13: 666683
  u=26 N=9: 675
  u=26 N=10: 28641
  u=26 N=11: 1118978
  u=27 N=6: 3
  u=27 N=7: 823
  u=27 N=8: 34107
  u=28 N=4: 8
  u=28 N=5: 586
  u=28 N=6: 22414
  u=29 N=2: 7
  u=29 N=3: 220
  u=29 N=4: 8090
  u=30 N=0: 3
  u=30 N=1: 36
done 44
""",
    "positive_trace": b"""u=28 N=6 5N+12u=366 (<=368: 1) aut=4
f8[0]=39 f8[1]=39 f8[2]=41 f8[3]=40 f8[4]=40 f8[5]=42 f8[6]=42 f8[7]=42 f8[8]=41\x20
direct cover(|R|=62,b=11)=1 nodes 1768
direct cover(|R|=62,b=10)=0 nodes 2422
direct cover(|R|=62,b=9)=0 nodes 28
v=0 chain:
  n=7 f7=23<=24, delete v=1 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=23<=24, delete v=3 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=23<=24, delete v=4 -> f6=12<=13; parent reached 1; ext+emC 595 extensions, target emitted 1
  n=7 f7=23<=24, delete v=5 -> f6=12<=13; parent reached 1; ext+emC 595 extensions, target emitted 1
  n=8 f8=39<=40, delete v=4 -> f7=23<=24; parent reached 1; ext+emC 1543 extensions, target emitted 1
SOL u=28 N=6 B=11 U=0000000000078590214c8809121b6181
  8->9 TOT=45: 13643 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 1 nodes 12
  8->9 TOT=44: 13643 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 0 nodes 2431
v=1 chain:
  n=7 f7=23<=24, delete v=1 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=23<=24, delete v=3 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=23<=24, delete v=4 -> f6=12<=13; parent reached 1; ext+emC 595 extensions, target emitted 1
  n=7 f7=23<=24, delete v=5 -> f6=12<=13; parent reached 1; ext+emC 595 extensions, target emitted 1
  n=8 f8=39<=40, delete v=4 -> f7=23<=24; parent reached 1; ext+emC 1543 extensions, target emitted 1
SOL u=28 N=6 B=11 U=0000000000078590214c8809121b6181
  8->9 TOT=45: 13643 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 1 nodes 12
  8->9 TOT=44: 13643 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 0 nodes 2431
v=2: f8=41>40, not a chain
v=3 chain:
  n=7 f7=24<=24, delete v=2 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=24<=24, delete v=3 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=24<=24, delete v=4 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=8 f8=40<=40, delete v=0 -> f7=24<=24; parent reached 1; ext+emC 794 extensions, target emitted 1
  n=7 f7=24<=24, delete v=0 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=1 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=24<=24, delete v=2 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=8 f8=40<=40, delete v=3 -> f7=24<=24; parent reached 1; ext+emC 174 extensions, target emitted 1
  n=7 f7=24<=24, delete v=0 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=1 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=24<=24, delete v=2 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=8 f8=40<=40, delete v=4 -> f7=24<=24; parent reached 1; ext+emC 174 extensions, target emitted 1
  n=7 f7=24<=24, delete v=0 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=1 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=6 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=8 f8=40<=40, delete v=5 -> f7=24<=24; parent reached 1; ext+emC 12 extensions, target emitted 1
  n=7 f7=24<=24, delete v=0 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=1 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=4 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=8 f8=40<=40, delete v=6 -> f7=24<=24; parent reached 1; ext+emC 561 extensions, target emitted 1
  n=7 f7=24<=24, delete v=0 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=1 -> f6=12<=13; parent reached 1; ext+emC 617 extensions, target emitted 1
  n=7 f7=24<=24, delete v=4 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=8 f8=40<=40, delete v=7 -> f7=24<=24; parent reached 1; ext+emC 561 extensions, target emitted 1
SOL u=28 N=6 B=11 U=000000000001cb044ce42060444ec301
  8->9 TOT=45: 1329 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 1 nodes 12
  8->9 TOT=44: 1329 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 0 nodes 2413
v=4 chain:
  n=7 f7=24<=24, delete v=2 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=24<=24, delete v=3 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=7 f7=24<=24, delete v=4 -> f6=12<=13; parent reached 1; ext+emC 1020 extensions, target emitted 1
  n=8 f8=40<=40, delete v=5 -> f7=24<=24; parent reached 1; ext+emC 794 extensions, target emitted 1
  n=7 f7=24<=24, delete v=2 -> f6=13<=13; parent reached 1; ext+emC 316 extensions, target emitted 1
  n=7 f7=24<=24, delete v=3 -> f6=13<=13; parent reached 1; ext+emC 316 extensions, target emitted 1
  n=7 f7=24<=24, delete v=5 -> f6=13<=13; parent reached 1; ext+emC 138 extensions, target emitted 1
  n=7 f7=24<=24, delete v=6 -> f6=13<=13; parent reached 1; ext+emC 138 extensions, target emitted 1
  n=8 f8=40<=40, delete v=6 -> f7=24<=24; parent reached 1; ext+emC 101 extensions, target emitted 1
  n=7 f7=24<=24, delete v=2 -> f6=13<=13; parent reached 1; ext+emC 316 extensions, target emitted 1
  n=7 f7=24<=24, delete v=3 -> f6=13<=13; parent reached 1; ext+emC 316 extensions, target emitted 1
  n=7 f7=24<=24, delete v=5 -> f6=13<=13; parent reached 1; ext+emC 138 extensions, target emitted 1
  n=7 f7=24<=24, delete v=6 -> f6=13<=13; parent reached 1; ext+emC 138 extensions, target emitted 1
  n=8 f8=40<=40, delete v=7 -> f7=24<=24; parent reached 1; ext+emC 101 extensions, target emitted 1
SOL u=28 N=6 B=11 U=000000000008004f2cb1860b0c10321c
  8->9 TOT=45: 1179 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 1 nodes 1777
  8->9 TOT=44: 1179 extensions, 1 are target; em9 budget>=0 1 prefilter 1 unique 1 SOLUTIONS 0 nodes 2467
v=5: f8=42>40, not a chain
v=6: f8=42>40, not a chain
v=7: f8=42>40, not a chain
v=8: f8=41>40, not a chain
deletion vertices whose full chain ends in an accepted 45 solution: 4
""",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--full", action="store_true",
                        help="also enumerate all inner candidates at total 44")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="nine-") as directory:
            reproduce(Path(directory).resolve(), args.full)
    except (Failure, OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"FAILED: {error}", file=sys.stderr)
        return 1
    if args.full:
        print("FULL CHECK PASSED. Inner enumeration matched with zero solutions at 44.")
    else:
        print("QUICK CHECK PASSED. Inner enumeration skipped. Use --full to include it.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
