"""Strictly compile the independent quantified consumer and verify its axiom readback."""
import json
import os
import pathlib
import re
import subprocess
import sys
import time

from ci_common import BUILD, REPO, SCRIPTS, SPEC, TOOLCHAIN, BINARY_SHA, guard, require, sha, write_json


def main():
    guard()
    sys.path.insert(0, str(BUILD))
    import lean_build as B
    spec = SPEC['consumer_probe']
    source = SCRIPTS / spec['path']
    require(sha(source) == spec['sha256'], 'Independent probe source changed')
    require(spec['sha256'] == '2996f0d758dd70fb3839c0e7812a58e4fa69c4aa1fb59b0d78e59e0d840a1a94',
            'Probe differs from the referee-reviewed source')
    targets = SPEC['targets']
    nodes = B.closure(targets)
    B.configure_source_replay(nodes)
    require(all(B.local_receipt_current(m, nodes[m], True) for m in targets),
            'Owned roots and exhaustive audit must first have exact current strict receipts')
    out = BUILD / 'contract-probe'
    out.mkdir(exist_ok=True)
    paths = [source, TOOLCHAIN / 'bin/lean']
    paths += [REPO / p for p in set(SPEC['files']) | set(SPEC['configuration_files'])]
    for module in targets:
        paths += B.outputs(nodes[module]['output'])
    before = {str(p): sha(p) for p in paths}
    stem = out / 'AllNeckContractCheck'
    command = [str(TOOLCHAIN / 'bin/lean'), '-j1', '-M10000', '-DwarningAsError=true',
               '-R', str(SCRIPTS), '-o', str(stem) + '.olean', '-i', str(stem) + '.ilean', str(source)]
    available_mib = B.memory_available_mib()
    require(available_mib >= 12048, 'Need 12048 MiB available for the isolated 10000 MiB consumer')
    start = time.time()
    with (out / 'compiler.log').open('wb') as log:
        proc = subprocess.Popen(command, cwd=SCRIPTS, env=B.ENV, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        for chunk in iter(proc.stdout.readline, b''):
            log.write(chunk)
            log.flush()
            print(chunk.decode(errors='replace'), end='', flush=True)
        code = proc.wait()
    after = {str(p): sha(p) for p in paths}
    text = (out / 'compiler.log').read_text()
    observed = {}
    duplicates = []
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text):
        if name in observed:
            duplicates.append(name)
        observed[name] = [a.strip() for a in body.split(',') if a.strip()]
    expected = spec['expected_axiom_heads']
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    require(set(spec['allowed_axioms']) == allowed, 'Allowed probe axioms changed')
    axiom_check = (not duplicates and set(observed) == set(expected)
                   and all(set(observed[name]) <= allowed for name in expected))
    artifacts = B.outputs(stem.with_suffix('.olean'))
    complete = all(p.is_file() for p in artifacts)
    record = {'purpose': spec['purpose'], 'source_sha256': sha(source), 'command': command,
              'cwd': str(SCRIPTS), 'exit_code': code, 'warningAsError': True,
              'elapsed_seconds': round(time.time() - start, 3), 'compiler_sha256': BINARY_SHA,
              'memory_mib': 10000, 'available_mib_before': available_mib,
              'before': before, 'after': after, 'inputs_unchanged': before == after,
              'observed_axioms': observed, 'axiom_check_passed': axiom_check,
              'artifacts': {str(p): sha(p) for p in artifacts if p.is_file()},
              'all_six_artifacts': complete, 'log_sha256': sha(out / 'compiler.log'),
              'passed': code == 0 and before == after and complete and axiom_check}
    write_json(out / 'receipt.json', record)
    guard()
    print(json.dumps({k: record[k] for k in ('exit_code', 'elapsed_seconds', 'inputs_unchanged',
                                            'axiom_check_passed', 'all_six_artifacts', 'passed')}))
    require(record['passed'], 'Independent strict all-neck consumer failed; see retained evidence')


if __name__ == '__main__':
    main()
