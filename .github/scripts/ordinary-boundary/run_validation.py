#!/usr/bin/env python3
"""Run the normal bounded project build, then the independently reviewed v2 strict collector."""
import datetime
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def phase(name, command, base, repo):
    build = base / 'build'
    start = time.monotonic()
    record = {'phase': name, 'command': command, 'cwd': str(repo),
              'started_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
    with (build / ('ci-' + name + '.log')).open('w') as log:
        process = subprocess.Popen(command, cwd=repo, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, bufsize=1)
        for line in process.stdout:
            log.write(line); log.flush()
            print(line, end='', flush=True)
        code = process.wait()
    record.update(exit_code=code, seconds=round(time.monotonic() - start, 3))
    (build / ('ci-' + name + '-exit.json')).write_text(json.dumps(record, indent=2) + '\n')
    return code


def main():
    if os.environ.get('GITHUB_ACTIONS') != 'true': raise RuntimeError('CI-only entry point')
    base = Path(os.environ['ORDINARY_CI_BASE']); repo = base / 'unit-vector-flows-lean'
    toolchain = Path(os.environ['ORDINARY_CI_TOOLCHAIN']); build = base / 'build'
    if os.environ.get('ORDINARY_CI_DISABLE_PEER_REUSE') != '1': raise RuntimeError('Peer reuse must be disabled')
    bootstrap = json.loads((build / 'ci-bootstrap/provenance.json').read_text())
    if (bootstrap.get('status') != 'ready' or bootstrap.get('all_six_external_parts') is not True
            or bootstrap.get('sources_and_configurations_unchanged') is not True):
        raise RuntimeError('External cache/source preflight did not pass')
    # Bootstrap's exit and complete external inventory are the gate; it must
    # finish successfully before this entry point is scheduled by the workflow.
    targets = (build / 'new-targets.txt').read_text().split()
    if len(set(targets)) != 23 or len(targets) != 23: raise RuntimeError('Expected exactly 23 strict targets')
    command = ['timeout', '--signal=INT', '--kill-after=30s', '330m', sys.executable, '-u',
               str(build / 'lean_build.py'), '--jobs', '3', '--strict', *targets]
    code = phase('build', command, base, repo)
    if code != 0: return code
    return phase('collector', [sys.executable, str(build / 'collect_ordinary_evidence.py'), '--write',
                              '--base', str(base), '--shared-repo', str(repo), '--toolchain', str(toolchain)], base, repo)


if __name__ == '__main__': sys.exit(main())
