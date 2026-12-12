"""Run every addendum checker in its own isolated interpreter; stop on the first failure."""
import subprocess, sys, pathlib
HERE = pathlib.Path(__file__).resolve().parent
SCRIPTS = ["verify_ternary_qubit.py", "verify_ternary_exact_cost.py",
           "verify_ternary_alt_construction.py", "independent_check.py"]
import sympy, platform
print(f"Python {platform.python_version()}; SymPy {sympy.__version__}")
for s in SCRIPTS:
    print(f"\n=== {s} ===", flush=True)
    r = subprocess.run([sys.executable, "-I", "-B", str(HERE / s)], cwd=HERE)
    if r.returncode:
        sys.exit(f"FAIL: {s} exited {r.returncode}")
print("\nALL PASS")
