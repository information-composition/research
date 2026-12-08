"""Replay the full proof-term graph with the stock Lean 4.28.0 kernel replayer.

Use: python run_kernel_replay.py [--download | --source PATH]
The locked toolchain's local source is preferred; --download permits exactly one
public, hash-checked upstream source file if it is absent. No project file is modified.
"""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = '7e01a1bf5c70fc6167d49c345d3bf80596e9a79b'
BLOB = '683aa50571aab22bc99d8f25b2cd7c4c30805319'
SHA256 = '7decb4f442215ffa9866d0801fc4eb8d21ba584334b5d662829bc595a848e60c'
URL = 'https://raw.githubusercontent.com/leanprover/lean4/' + LEAN_COMMIT + '/src/LeanChecker/Replay.lean'


def output(cmd):
    return subprocess.check_output(cmd, cwd=ROOT, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--download', action='store_true', help='permit fetching the pinned upstream replay source')
    parser.add_argument('--source', type=Path, help='local copy of the official src/LeanChecker/Replay.lean')
    parser.add_argument('--inside-lake', action='store_true', help=argparse.SUPPRESS)
    opt = parser.parse_args()
    if not opt.inside_lake:
        # Lake sets the official dependency paths; our checked verifier then prepends
        # a private temporary directory *without* installing anything globally.
        cmd = ['lake','env',sys.executable,str(Path(__file__).resolve()),'--inside-lake']
        if opt.source: cmd.extend(['--source', str(opt.source.resolve())])
        if opt.download: cmd.append('--download')
        return subprocess.run(cmd, cwd=ROOT).returncode
    if LEAN_COMMIT not in output(['lean','--version']):
        raise SystemExit('Incorrect Lean binary; install the revision in lean-toolchain.')
    prefix = Path(output(['lean','--print-prefix']))
    source = opt.source or prefix/'src'/'lean'/'LeanChecker'/'Replay.lean'
    if source.is_file():
        code = source.read_bytes()
    elif opt.source:
        raise SystemExit('The explicitly supplied upstream source was not found.')
    elif opt.download:
        with urllib.request.urlopen(URL, timeout=60) as response:
            code = response.read(131073)
    else:
        raise SystemExit('Pinned LeanChecker source not found; use --source PATH or --download.')
    # The immutable upstream blob uses LF (including on installations unpacked
    # with CRLF line conversion). Check exact Git identity before executing it.
    code = code.replace(b'\r\n', b'\n')
    identity = hashlib.sha1(b'blob '+str(len(code)).encode('ascii')+b'\0'+code).hexdigest()
    if identity != BLOB or hashlib.sha256(code).hexdigest() != SHA256:
        raise SystemExit('Upstream verifier source does not match the pinned Git blob: '+identity)
    print('Official LeanChecker.Replay source verified: '+identity, flush=True)
    with tempfile.TemporaryDirectory(prefix='release007-kernel-replay-') as scratch:
        d=Path(scratch); srcroot=d/'src'; outroot=d/'out'
        (srcroot/'LeanChecker').mkdir(parents=True); (outroot/'LeanChecker').mkdir(parents=True)
        src=srcroot/'LeanChecker'/'Replay.lean'; src.write_bytes(code)
        env=os.environ.copy()
        env['LEAN_PATH']=str(outroot)+os.pathsep+env.get('LEAN_PATH','')
        subprocess.run(['lean','--root='+str(srcroot),'-o',str(outroot/'LeanChecker'/'Replay.olean'),str(src)],
                       cwd=ROOT,env=env,check=True)
        return subprocess.run(['lean','--run',str(ROOT/'KernelReplay.lean')],cwd=ROOT,env=env).returncode


if __name__=='__main__':
    raise SystemExit(main())
