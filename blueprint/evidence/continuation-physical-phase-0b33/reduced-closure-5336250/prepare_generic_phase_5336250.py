"""Preparation only for the exact reduced phase closure; never invokes Lean."""
import importlib.util
import json
from pathlib import Path
import subprocess

STATE = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/validation-expanded')
PIN = '5336250ded286a375a9cabe30af952e0053f573a'
assert subprocess.check_output(['git', '-C', '/home/agent/jain-0b33', 'rev-parse', 'HEAD'], text=True).strip() == PIN
spec = importlib.util.spec_from_file_location('qualified_phase_preparation', STATE / 'qualified_diagnostic_full_4096.py')
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
driver.PREPARE_ONLY = True
roots = ['JainFirst.Unconditional.ContinuationPhysicalPhase.' + name for name in
         ('DualContinuity', 'LinearSlice', 'ComponentTest', 'PhysicalPullback', 'ReferenceComponentTest')]
result = driver.main(roots)
assert result == 0
for path, digest in list(driver.EXPECTATIONS.items()):
    driver.expect(Path(path), digest, 'preparation-final-rehash')
assert subprocess.check_output(['git', '-C', '/home/agent/jain-0b33', 'rev-parse', 'HEAD'], text=True).strip() == PIN
print('Preparation complete; final inherited-file rehash matched; no Lean invocation.', flush=True)
