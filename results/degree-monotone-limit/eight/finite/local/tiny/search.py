"""Compile the finite search, check coverage, and compare each reported count."""
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def replay():
    local = run_path(str(ROOT / "certify.py"))
    local["coverage"]()
    totals = [0]*5
    rows = []
    with TemporaryDirectory() as temp:
        binary = str(Path(temp) / "search")
        run(["c++", "-std=c++17", "-O3", str(ROOT / "core.cpp"), "-o", binary], check=True)
        for n, lo, hi, group in local["CASES"]:
            out = run([binary, str(n), str(lo), str(hi), str(group)],
                      check=True, stdout=-1, text=True).stdout
            entries = out.splitlines()
            if len(entries) != hi-lo+1:
                raise ValueError((n, entries))
            for e, entry in enumerate(entries, lo):
                row = list(map(int, entry.split()))
                if len(row) != 9 or row[:3] != [n, e, group] or row[-1] != 0:
                    raise ValueError((n, e, row))
                rows.append(entry)
                for j in range(5):
                    totals[j] += row[3+j]
    return rows, totals


if __name__ == "__main__":
    rows, totals = replay()
    if rows != (ROOT / "enumeration.txt").read_text(encoding="utf-8").splitlines():
        raise ValueError("enumeration counts differ")
    print("order-size pairs", len(rows))
    print("high_graphs shapes assignments cores completions")
    print(*totals)
    print("saturated completions", 0)
