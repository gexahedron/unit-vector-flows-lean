"""Bind the scheduler graph to Lean's actual import parser before any reuse."""
import json
import os
import subprocess

from ci_common import BUILD, TOOLCHAIN, SCRIPTS, sha, require, write_json


def verify_exact_imports(builder, nodes):
    parser = SCRIPTS / 'ImportHeaders.lean'
    stderr = BUILD / 'exact-import-parser.log'
    records = {}
    with stderr.open('wb') as errors:
        proc = subprocess.Popen(
            [str(TOOLCHAIN / 'bin/lean'), '-j1', '-M1024', '--run', str(parser)],
            cwd=BUILD,
            env=dict(os.environ, LEAN_PATH=str(TOOLCHAIN / 'lib/lean')),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors,
            text=True, bufsize=1)
        try:
            for module, node in sorted(nodes.items()):
                source = node['source']
                before = sha(source)
                proc.stdin.write(str(source) + '\n')
                proc.stdin.flush()
                line = proc.stdout.readline()
                require(bool(line), 'Pinned import parser stopped: ' + module)
                result = json.loads(line)
                require(result['ok'], 'Import header failed: ' + module)
                require(sha(source) == before, 'Source changed during import parse: ' + module)
                parsed = [row[0] for row in result['imports']]
                # Core imports are supplied by the separately pinned compiler.
                effective = [name for name in parsed if builder.locate(name)[0] is not None]
                expected = [name for name in node['imports'] if builder.locate(name)[0] is not None]
                require(effective == expected, 'Scheduler import graph differs from Lean: ' + module)
                require(all(name in nodes for name in effective), 'Missing non-core import: ' + module)
                records[module] = {'source_sha256': before, 'imports': result['imports']}
        finally:
            proc.stdin.close()
            proc.wait(timeout=30)
    require(proc.returncode == 0, 'Pinned import parser exited unsuccessfully')
    write_json(BUILD / 'exact-import-closure.json', {
        'schema': 'base-conservation-resume-exact-import-closure/v1',
        'parser_sha256': sha(parser), 'compiler_sha256': sha(TOOLCHAIN / 'bin/lean'),
        'modules': records,
        'scope': 'Actual Lean header parse matches every non-core scheduler edge. This is import verification, not theorem compilation.'})
