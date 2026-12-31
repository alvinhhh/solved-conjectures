"""Run the finite checks for saturation by degree-monotone paths."""
from pathlib import Path
import subprocess
import sys


CHECKS = (
    "check.py",
    "bounds/check.py",
    "large/balances.py",
    "large/verify_blocks.py",
    "large/padding.py",
    "large/strong.py",
    "large/forest.py",
    "large/cycles.py",
    "large/support.py",
    "large/nine.py",
    "large/depth.py",
    "large/slots.py",
    "large/rings.py",
    "large/ten_costs.py",
    "large/ten_graph.py",
    "large/eleven_costs.py",
    "large/twelve_costs.py",
    "large/thirteen_costs.py",
    "large/uniform_costs.py",
    "seven/check.py",
    "seven/small/certify.py",
    "seven/small/first.py",
    "seven/small/lower.py",
    "seven/small/twenty.py",
    "residues/check.py",
    "residues/verify_table.py",
    "eight/check.py",
    "eight/balances.py",
    "eight/padding.py",
    "eight/finite/blocks.py",
    "eight/finite/charges.py",
    "eight/finite/cutoff.py",
    "eight/finite/crosscheck.py",
    "eight/finite/families.py",
    "eight/finite/witnesses.py",
    "eight/finite/residue.py",
    "eight/finite/lower135.py",
    "eight/finite/nonpeak135.py",
    "eight/finite/count135.py",
    "eight/finite/apex247.py",
    "eight/finite/cubic247.py",
    "eight/finite/clusters247.py",
    "eight/finite/residue247.py",
    "eight/finite/small_witnesses.py",
    "eight/finite/short_orders.py",
    "eight/finite/two.py",
    "eight/finite/small_table.py",
    "eight/finite/four_gap.py",
    "eight/finite/line_two.py",
    "eight/finite/line_two_blocks.py",
    "eight/finite/ten_cycle.py",
    "eight/finite/triangle_blocks.py",
    "eight/finite/two_peaks.py",
    "eight/finite/three_top.py",
    "eight/finite/three_groups.py",
    "eight/finite/line_three.py",
    "eight/finite/local/subcubic.py",
    "eight/finite/local/deficit_three.py",
    "eight/finite/local/deficit_two.py",
    "eight/finite/local/many.py",
    "eight/finite/local/one_triangle.py",
    "eight/finite/local/four_small.py",
    "eight/finite/local/cores.py",
    "eight/finite/local/construct.py",
    "eight/finite/local/construct_verify.py",
    "eight/finite/local/table.py",
    "eight/finite/local/tiny/certify.py",
    "eight/finite/local/tiny/search.py",
)

# Isolated Python omits the script directory. Only two checks import siblings.
LOCAL = (
    'import os,runpy,sys;sys.argv.pop(0);'
    'sys.path.insert(0,os.path.dirname(sys.argv[0]) or ".");'
    'runpy.run_path(sys.argv[0],run_name="__main__")'
)


def main():
    root = Path(__file__).resolve().parent
    mode = "-IB" + "O" * sys.flags.optimize
    for name in CHECKS:
        path = root / name
        command = [sys.executable, mode]
        if name in ("eight/padding.py", "eight/finite/cutoff.py"):
            command.extend(["-c", LOCAL])
        subprocess.run([*command, path.name], cwd=path.parent, check=True)


if __name__ == "__main__":
    main()
