"""Run the exact examples and compare both complete output streams byte for byte."""

from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    flags = "-IB" + "O" * sys.flags.optimize
    for script, transcript in (("check.py", "results.md"), ("traces.py", "traces.md")):
        output = subprocess.check_output([sys.executable, flags, script], cwd=directory)
        if output != (directory / transcript).read_bytes():
            raise SystemExit(f"{script} output differs from {transcript}")
        sys.stdout.buffer.write(output)


if __name__ == "__main__":
    main()
