#!/usr/bin/env python3
"""Exercise the reported enumerate/open PID reuse race without real signals."""
import importlib.util
from pathlib import Path
from unittest.mock import patch, Mock
import json

root = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('batch_pid_review', root / 'identity-face-batch.py')
b = importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
results = []
for case, environ, expected in [
    ('same_owned_process', b'JAIN_PR262_BATCH_CHILD=owned\0', True),
    ('pid_recycled_between_enumeration_and_open', b'UNRELATED=1\0', False),
    ('different_owned_invocation', b'JAIN_PR262_BATCH_CHILD=owned-extra\0', False),
    ('process_exited_after_open', FileNotFoundError(), False),
    ('process_marker_unreadable_after_open', PermissionError(), False),
]:
    state = {'opened': False}
    def open_pid(pid):
        assert pid == 101
        state['opened'] = True
        return 7
    def read_marker():
        assert state['opened'], 'Marker must be checked after pinning the process'
        if isinstance(environ, Exception):
            raise environ
        return environ
    marker = Mock()
    marker.read_bytes.side_effect = read_marker
    proc = Mock()
    proc.__truediv__ = Mock(return_value=proc)
    proc.read_bytes = marker.read_bytes
    with patch.object(b, 'marked_processes', return_value=[101]), \
         patch.object(b.os, 'pidfd_open', side_effect=open_pid, create=True), \
         patch.object(b, 'Path', return_value=proc), \
         patch.object(b.signal, 'pidfd_send_signal', create=True) as send, \
         patch.object(b.os, 'close') as close:
        b.signal_marked('owned', 2)
        assert send.called == expected, case
        if expected:
            send.assert_called_once_with(7, 2)
        close.assert_called_once_with(7)
    results.append({'case': case, 'passed': True, 'signal_expected': expected})
out = {'checks': results, 'real_processes_signalled': False}
(root / 'pid-reuse-checks.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps(out))
