#!/usr/bin/env python
"""Bound actual Lean invocations; bind strict local compilations to exact inputs."""
import atexit
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

BASE = Path('/workspace/scratch/9171561f449d')
REPO = BASE / 'unit-vector-flows-lean'
REAL = BASE / 'lean-4.36.0-linux/bin/lean'
RECEIPTS = BASE / 'strict-receipts'
RECEIPTS.mkdir(exist_ok=True)
ARGS = sys.argv[1:]
sources = [Path(s).resolve() for s in ARGS if s.endswith('.lean') and Path(s).is_file()]
if not sources:
    os.execv(str(REAL), [str(REAL), *ARGS])
source = sources[-1]
is_project = source.is_relative_to(REPO / 'JainFirst')
extra = ['-j1', '-M4096', '-DwarningAsError=true']

def sha(path):
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except FileNotFoundError:
        return None

def parts(path):
    stem = str(path.with_suffix(''))
    return {s: sha(Path(stem + s)) for s in (
        '.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')}

def config():
    return {p: sha(REPO / p) for p in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']}

search_paths = [Path(p).resolve() for p in os.environ.get('LEAN_PATH', '').split(':') if p]
search_paths.append(BASE / 'lean-4.36.0-linux/lib/lean')
source_paths = [REPO, *sorted((REPO / '.lake/packages').iterdir()), BASE / 'lean-4.36.0-linux/src/lean']
imports = []
for line in source.read_text().splitlines():
    match = re.match(r'(?:public |private )?import\s+(?:all\s+)?([^\s]+)', line)
    if match:
        imports.append(match[1])

def input_bindings():
    result = {}
    for module in imports:
        relative = Path(module.replace('.', '/'))
        artifact = next((p / relative.with_suffix('.olean') for p in search_paths
                         if (p / relative.with_suffix('.olean')).is_file()), None)
        src = next((p / relative.with_suffix('.lean') for p in source_paths
                    if (p / relative.with_suffix('.lean')).is_file()), None)
        result[module] = {
            'source': str(src) if src else None,
            'source_sha256': sha(src) if src else None,
            'artifact': str(artifact) if artifact else None,
            'artifact_sha256': parts(artifact) if artifact else None,
        }
    return result

is_lake_setup = any(arg == '--setup' or arg.startswith('--setup=') for arg in ARGS)
status_kind = 'lake' if is_lake_setup else 'direct'
status_module = (str(source.relative_to(REPO).with_suffix('')).replace('/', '.')
                 if is_project else source.stem + '.' + hashlib.sha256(str(source).encode()).hexdigest()[:12])
status_dir = BASE / 'strict-status' / status_kind
status_dir.mkdir(parents=True, exist_ok=True)
status_path = status_dir / (status_module + '.json')
status_token = str(time.time_ns())
status = {'module': status_module, 'source': str(source), 'kind': status_kind,
          'token': status_token, 'queued_epoch': time.time(), 'phase': 'waiting'}

def update_status(**fields):
    status.update(fields)
    temporary = status_path.with_name(status_path.name + '.' + status_token + '.tmp')
    temporary.write_text(json.dumps(status) + '\n')
    temporary.replace(status_path)

def remove_status():
    try:
        if json.loads(status_path.read_text()).get('token') == status_token:
            status_path.unlink()
    except (FileNotFoundError, json.JSONDecodeError):
        pass

update_status()
atexit.register(remove_status)
reservation_path = BASE / 'proof-slot-reservation.json'
reservation_mtime = None
reservation_data = {}

def reserve_proof_slot():
    global reservation_mtime, reservation_data
    try:
        mtime = reservation_path.stat().st_mtime_ns
    except FileNotFoundError:
        return False
    if mtime != reservation_mtime:
        try:
            reservation_data = json.loads(reservation_path.read_text())
            reservation_mtime = mtime
        except (FileNotFoundError, json.JSONDecodeError):
            return False
    # Existing direct invocations predate status records. Their recorded receipt
    # timestamps change when those checks finish, automatically ending this part
    # of the reservation even while their authors are editing the next repair.
    for module, initial_mtime in reservation_data.get('legacy_pending', {}).items():
        path = RECEIPTS / (module + '.json')
        try:
            current_mtime = path.stat().st_mtime_ns
        except FileNotFoundError:
            current_mtime = None
        if current_mtime == initial_mtime:
            return True
    direct_dir = BASE / 'strict-status/direct'
    for path in direct_dir.glob('*.json'):
        try:
            if json.loads(path.read_text()).get('phase') == 'waiting':
                return True
        except (FileNotFoundError, json.JSONDecodeError):
            pass
    return False

locks = [(BASE / f'lean-slot-{i}.lock').open('a') for i in range(2)]
chosen = None
while chosen is None:
    reserve = reserve_proof_slot()
    eligible = locks[:1] if is_lake_setup and reserve else (list(reversed(locks)) if reserve else locks)
    for lock in eligible:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            chosen = lock
            break
        except BlockingIOError:
            pass
    if chosen is None:
        time.sleep(0.1)

update_status(phase='preflight', slot=locks.index(chosen), acquired_epoch=time.time())
before = {'source_sha256': sha(source), 'config': config(), 'imports': input_bindings()}
setup_path = None
for i, arg in enumerate(ARGS[:-1]):
    if arg == '--setup':
        setup_path = Path(ARGS[i + 1]).resolve()
for arg in ARGS:
    if arg.startswith('--setup='):
        setup_path = Path(arg.split('=', 1)[1]).resolve()
setup_data = setup_path.read_bytes() if setup_path and setup_path.is_file() else None
started = time.time()
command = [str(REAL), *extra, *ARGS]
update_status(phase='compiling', started_epoch=started, command=command)
proc = subprocess.run(command, capture_output=True)
sys.stdout.buffer.write(proc.stdout)
sys.stderr.buffer.write(proc.stderr)
after = {'source_sha256': sha(source), 'config': config(), 'imports': input_bindings()}
unchanged = before == after
code = proc.returncode if unchanged else 91
if is_project:
    relative = source.relative_to(REPO)
    module = str(relative.with_suffix('')).replace('/', '.')
    output = None
    for i, arg in enumerate(ARGS[:-1]):
        if arg == '-o':
            output = Path(ARGS[i+1]).resolve()
    for arg in ARGS:
        if arg.startswith('-o') and len(arg) > 2:
            output = Path(arg[2:]).resolve()
    record = {
        'module': module, 'source': str(relative), 'command': command,
        'real_compiler_sha256': sha(REAL), 'toolchain': (REPO / 'lean-toolchain').read_text().strip(),
        'started_epoch': started, 'elapsed_seconds': round(time.time() - started, 3),
        'exit_code': code, 'inputs_unchanged': unchanged, 'before': before, 'after': after,
        'output_artifacts': parts(output) if output else None,
        'max_compiler_processes': 2, 'compiler_threads': 1,
        'setup_input_path': str(setup_path) if setup_path else None,
        'setup_input_sha256': hashlib.sha256(setup_data).hexdigest() if setup_data else None,
    }
    if setup_data is not None:
        setup_archive_dir = BASE / 'strict-setups'
        setup_archive_dir.mkdir(exist_ok=True)
        setup_archive = setup_archive_dir / (module + '.setup.json.gz')
        setup_archive.write_bytes(gzip.compress(setup_data, mtime=0))
        record['setup_input_gzip'] = str(setup_archive)
        if proc.returncode == 0 and setup_path and setup_path.is_relative_to(REPO / '.lake/build'):
            if setup_path.is_file() and setup_path.read_bytes() == setup_data:
                setup_path.unlink()
    (RECEIPTS / (module + '.json')).write_text(json.dumps(record, indent=2) + '\n')
    (RECEIPTS / (module + '.log')).write_bytes(proc.stdout + proc.stderr)
if not unchanged:
    print('Strict build input mutation detected; outputs are not accepted.', file=sys.stderr)
sys.exit(code)
