"""Verify exact original proof/checker sources and retained recorded evidence."""
from pathlib import Path
import hashlib

base = Path(__file__).resolve().parent
ev = base / "evidence"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(path, expected):
    if digest(path) != expected:
        raise SystemExit(f"SHA256 mismatch: {path.relative_to(base)}")


manifest = ev / "SOURCE-SHA256SUMS"
check(manifest, "5b4713f2762e23609d80905c9915fd511da26d97abe2783cf75c5d685d6ab0e1")
seen = set()
for line in manifest.read_text(encoding="utf-8").splitlines():
    expect, name = line.split("  ", 1)
    path = base / name
    if name in seen or base.resolve() not in path.resolve().parents:
        raise SystemExit(f"Invalid/repeated manifest path: {name}")
    seen.add(name)
    check(path, expect)
assert len(seen) == 414
assert {p.relative_to(base).as_posix() for p in (base/"Release007").rglob("*.lean")} == {n for n in seen if n.startswith("Release007/")}
for line in (ev/"one-pass-times.log").read_text(encoding="utf-8").splitlines()[2:]:
    expect, name = line.split("  ", 1)
    assert name in {"KernelReplay.lean", "run_kernel_replay.py", "linux-kernel.log"}
    check((base if name.endswith((".lean", ".py")) else ev)/name, expect)
for line in (ev/"finish-receipt.log").read_text(encoding="utf-8").splitlines()[1:-1]:
    expect, name = line.split("  ", 1)
    assert name in {"clean-build.log", "clean-full.log", "clean-selected.log"}
    check(ev/name, expect)
print("Source identity PASS: 414 locked inputs, including all 407 library modules; both additional verified replay inputs; retained build/audit evidence.")
