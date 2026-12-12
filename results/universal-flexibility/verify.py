"""Build and run the finite check with a C11 compiler in a temporary directory."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    source = Path(__file__).resolve().with_name("verify.c")
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "verify"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Wall", "-Wextra",
                        str(source), "-o", str(binary)], check=True)
        subprocess.run([str(binary)], check=True)


if __name__ == "__main__":
    main()
