"""Check both endpoints of the cumulative selection interval."""
from pathlib import Path
import runpy
import sys


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    sys.path.insert(0, str(root / "equalization"))
    try:
        runpy.run_path(str(root / "equalization" / "verify.py"), run_name="__main__")
    finally:
        sys.path.pop(0)
    runpy.run_path(str(root / "prefix" / "check.py"), run_name="__main__")
