"""Compile the order 7–9 enumeration and check its complete output."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def main():
    root = Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "enumerate")
        run(["cc", "-std=c11", "-O3", str(root / "check.c"), "-o", binary], check=True)
        rows = run([binary], check=True, stdout=-1, text=True).stdout.splitlines()
    if rows != (root / "first.txt").read_text(encoding="utf-8").splitlines():
        raise ValueError("different enumeration")
    counts = [list(map(int,x.split())) for x in rows if x and x[0].isdigit()]
    if [(r[0],r[1]) for r in counts] != [(n,e) for n,m in ((7,12),(8,15),(9,15))
                                          for e in range(m+1)]:
        raise ValueError("size coverage")
    print("order-size pairs", len(counts), "leaves", sum(r[2] for r in counts))
    print("minima", [(r[0],r[1]) for r in counts if r[5]])


if __name__ == "__main__":
    main()
