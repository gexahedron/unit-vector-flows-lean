"""Bounded source/disabled-gate checks; never enables or runs the blueprint builder."""
import copy
import importlib.util
import json
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    helper = root / 'relative_universal_blueprint_export_f0de.py'
    spec = importlib.util.spec_from_file_location('inactive_adapter_check', helper)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    checks = []
    fixture = root / 'disabled-request-fixture'
    path = fixture / m.REQUEST
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((root / 'pending-request.json').read_bytes())
    for mode in ('--prepare', '--export'):
        p = subprocess.run([sys.executable, '-B', str(helper), mode], cwd=fixture, capture_output=True)
        value = m.decode(p.stderr)
        assert p.returncode == 1 and not p.stdout
        assert value['reason'] == 'Disabled: actual complete seven-origin acceptance and final review are unavailable'
        assert value['mathematical_acceptance_asserted_by_exporter'] is False
        checks.append({'fixture': 'disabled-' + mode[2:],
                       'result': 'rejected before Git/context/build/network', 'exit_code': p.returncode})
    observed = m.decode((root / 'observed-540-predecessor-contracts.json').read_bytes())
    request = m.request_template()
    request['baseline']['predecessor_contract_sha256'] = observed['predecessor_contract_sha256']
    data = {'nodes': list(observed['records'].values())}
    m.predecessor_contracts(data, request)
    checks.append({'fixture': 'exact-full-predecessor-records',
                   'result': 'accepted by pure record checker only'})
    for name in (m.DATA, m.SECTIONS, m.FREDHOLM):
        changed = copy.deepcopy(data)
        node = next(x for x in changed['nodes'] if x['id'] == name)
        node['statement'] += ' '
        try:
            m.predecessor_contracts(changed, request)
        except ValueError as e:
            assert str(e) == 'Complete independently reviewed predecessor contract differs: ' + name
        else:
            raise AssertionError('changed full contract accepted')
        checks.append({'fixture': 'unchanged-status-modified-statement-' + name,
                       'result': 'rejected by full-record hash'})
    raw = m.blueprint_encode({'nodes': [
        {'id': m.ACTION, 'statement': 'target'},
        {'id': 'peer', 'statement': 'preserved'}]}).decode()
    m.check_peer_records(raw, raw)
    changed = raw.replace('"statement": "preserved"', '"statement" : "preserved"')
    assert m.decode(changed) == m.decode(raw)
    try:
        m.check_peer_records(raw, changed)
    except ValueError as e:
        assert str(e) == 'Peer node bytes changed: peer'
    else:
        raise AssertionError('raw peer formatting change accepted')
    checks.append({'fixture': 'json-equal-peer-format-change',
                   'result': 'rejected by literal raw record comparison'})
    report = {'schema': 'relative-universal-disabled-adapter-source-checks-v1',
              'helper_sha256': m.sha(helper.read_bytes()), 'proof_acceptance': False,
              'actual_blueprint_build_run': False, 'remote_calls': 0,
              'git_refs_changed': 0, 'checks': checks}
    (root / 'source-checks.json').write_bytes(m.encoded(report))
    print(json.dumps({'checks': len(checks),
                      'sha256': m.sha((root / 'source-checks.json').read_bytes()),
                      'actual_blueprint_build_run': False, 'remote_calls': 0}))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('This source-check program requires assertions; Python -O is forbidden')
    main()
