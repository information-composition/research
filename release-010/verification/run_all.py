#!/usr/bin/env python3
"""Replay all finite exact checks for Release 010.

Requires Python 3 with SymPy installed. Each original signed-source checker
runs in its own isolated interpreter. This driver is not a mathematical proof
of the quantified lower bounds; those follow from the paper.
"""
from pathlib import Path
import subprocess
import sys
import sympy

ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    "verify_raw_binary_qubit.py",
    "verify_binary_cost_qubit.py",
    "verify_qutrit_ternary_threshold.py",
    "verify_qubit_faithful_growth.py",
    "verify_unrestricted_qubit_growth.py",
    "verify_faithful_qutrit_growth.py",
    "independent_qubit_audit.py",
    "verify_qubit_faithful_independent.py",
    "verify_raw_and_ternary_independent.py",
    "verify_integrated_math.py",
    "verify_stationary_lemmas.py",
)

def main():
    if not __debug__:
        raise RuntimeError("Run without Python -O; assertions must be active.")
    print(f"Python {sys.version.split()[0]}; SymPy {sympy.__version__}", flush=True)
    for name in SCRIPTS:
        print(f"\n=== {name} ===", flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(ROOT / name)],
                       cwd=ROOT, check=True)
    print(f"\nPASS: all {len(SCRIPTS)} exact replay scripts completed.", flush=True)

if __name__ == "__main__":
    main()
