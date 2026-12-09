"""Run the ten finite regression suites directly from the public package."""
from hashlib import sha256
from pathlib import Path
import os
import platform
import subprocess
import sys
import sympy

BASE = Path(__file__).resolve().parent
CASES = (
    "verify_raw_face_coordinate.py", "verify_sequel_second.py",
    "verify_general_implication_inherited_transfer.py", "verify_raw_tni_nerve_completion.py",
    "verify_raw_tni_restricted_tight_gluing.py", "verify_general_implication_local_cutoff.py",
    "verify_general_implication_tni_secondary.py", "verify_six_conditional_scope_top.py",
    "verify_finite_joint_path_grade_lift.py", "verify_graded_two_arrow_alignment.py",
)
def main():
    print("Python", platform.python_version(), "SymPy", sympy.__version__, flush=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONIOENCODING="utf-8")
    for name in CASES:
        data = (BASE / name).read_bytes().replace(b"\r\n", b"\n")
        print("\n" + name + "\nLF-normalized SHA-256:", sha256(data).hexdigest(), flush=True)
        run = subprocess.run([sys.executable, "-B", str(BASE / name)], cwd=BASE, env=env,
                             text=True, capture_output=True, encoding="utf-8", errors="strict")
        print(run.stdout.rstrip(), flush=True)
        if run.stderr.strip():
            print(run.stderr.rstrip(), file=sys.stderr, flush=True)
        if run.returncode or "PASS" not in run.stdout.upper():
            raise SystemExit(run.returncode or 1)
    print("\nAll ten finite regression suites passed.", flush=True)

if __name__ == "__main__":
    main()
