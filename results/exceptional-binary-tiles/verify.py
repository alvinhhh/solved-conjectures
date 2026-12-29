"""Run both orbit counts and test the affine representatives."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
import sys


def load(filename):
    return run_path(str(Path(__file__).resolve().with_name(filename)))


def main():
    records = StringIO()
    with redirect_stdout(records):
        load("classify.py")["enumerate_classes"](True)
    lines = records.getvalue().splitlines()
    expected = (
        "generators 30", "multiset orbits 41", "ordered covers 3409560000",
        "direction orbits 187", "offsets before stabilizers 1333",
        "normalized stacks 57202924584960000",
        "6 5 13 44", "7 15 57 242", "8 21 117 437", "affine classes 723",
    )
    for line in expected:
        if lines.count(line) != 1:
            raise ArithmeticError(("direct enumeration", line))
    ids = [int(row.split()[1]) for row in lines if row.startswith("class ")]
    if ids != list(range(1, 724)):
        raise ArithmeticError("expected one representative for each class")
    print("Direct enumeration verified 723 affine classes")
    load("dual_count.py")["main"]()
    original = sys.stdin
    try:
        for filename in ("profiles.py", "flats.py"):
            records.seek(0)
            sys.stdin = records
            load(filename)["main"]()
    finally:
        sys.stdin = original


if __name__ == "__main__":
    main()
