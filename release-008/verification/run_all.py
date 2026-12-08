"""Replay the standalone deterministic finite control suites."""
from pathlib import Path
import subprocess
import sys

SUITES = (
    "verify_exact_all_cuts.py", "verify_uniform_nuclear.py",
    "verify_profiles_exact.py", "verify_profiles_numeric.py",
    "verify_average_cuts.py", "verify_square_root_obstruction.py",
    "verify_rank_tester.py",
)
here = Path(__file__).resolve().parent
for filename in SUITES:
    print("\n==", filename, "==", flush=True)
    subprocess.run([sys.executable, "-I", "-B", str(here / filename)], check=True)
print("\nPASS: all seven finite control suites", flush=True)
