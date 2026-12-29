"""Reproduce the exact computations for seven coupons with Python 3.10+."""
from pathlib import Path
import subprocess
import sys

CHECKS = (
    "three", "omission", "mean", "draw4", "omit4", "draw5", "omit5", "draw6",
    "draw7", "draw8", "draw9", "draw10", "draw13", "short", "middle", "tail", "witness",
    "anchor", "pairbound", "common", "blocks", "power",
)


def main():
    root = Path(__file__).resolve().parent
    for name in CHECKS:
        print("Checking", name, flush=True)
        flags = ["-I", "-B"] + ["-O"] * sys.flags.optimize
        subprocess.run([sys.executable, *flags, str(root / (name + ".py"))], check=True)
    print("All", len(CHECKS), "checks passed.")


if __name__ == "__main__":
    main()
