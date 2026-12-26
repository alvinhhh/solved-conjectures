"""Full numerical verification of the main construction and small certificates."""
import json
from pathlib import Path


import audit
import check_exceptions
import sharper
from universal import finite, check

def main():
    finite()
    sharper.patchcheck()
    audit.proof_tables()
    audit.independent()
    cases = json.loads(Path(__file__).with_name("exceptions.json").read_text())
    for n in range(16, 348, 2):
        if str(n) in cases:
            p = check_exceptions.verify(n, cases[str(n)])
        else:
            p = sharper.verify(n, full=True)
        check(p >= n//4-2 and (n < 28 or 5*p >= n), ("uniform bounds", n, p))
        if n % 24 == 4:
            check(p == n//4-1, ("method bound", n, p))
    print("All 166 even orders from 16 through 346 verified in full.")

if __name__ == "__main__":

    main()
