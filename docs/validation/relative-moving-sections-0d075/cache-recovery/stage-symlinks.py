#!/usr/bin/env python3
"""Stage only verified symlinks, without modifying any retained artifact."""
import hashlib
import json
import os
from pathlib import Path
import platform
import time

BASE = Path('/tmp/jain-0d075/local-cohort-feasibility')
REPORT = BASE / 'source-abi-assessment.json'
REPORT_SHA = '49ce7369fa0f22530f40a94e9460110ff5b4ac913924acdf2c005fd4832f7155'
NS = Path('/tmp/jain-0d075/build/namespace-recovered')
REPO = Path('/tmp/jain-0d075/repo')
TOOLCHAIN = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain')
PACKAGES = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
EXT = Path('/workspace/scratch/c70ead4e90cf/lean-build/area-certificate-metadata/provenance/external-artifacts.json')

raw = REPORT.read_bytes()
assert hashlib.sha256(raw).hexdigest() == REPORT_SHA
d = json.loads(raw)
assert not any(d[k] for k in ['errors', 'missing_paths', 'unstable_paths',
                             'remaining_physical_parts', 'missing_original_inputs'])
assert len(d['source_checks']) == len(d['original_receipts']) == 2456
assert len(d['current_original_inputs']) == 24524
assert len(d['external_module_checks']) == 8290
assert len(d['matched_physical_parts']) == 21054
ext_raw = EXT.read_bytes()
assert hashlib.sha256(ext_raw).hexdigest() == d['external_inventory_sha256']
external = json.loads(ext_raw)
parts = {}
for relative, row in d['matched_physical_parts'].items():
    parts[relative] = {'path': row['path'], 'sha256': row['sha256']}
for module, row in external.items():
    for suffix, item in row['artifacts'].items():
        relative = module.replace('.', '/') + suffix
        target = str(PACKAGES / item['path'].split('/.lake/packages/', 1)[1])
        if relative in parts:
            assert parts[relative]['sha256'] == item['sha256']
        else:
            parts[relative] = {'path': target, 'sha256': item['sha256']}
assert len(parts) == (2456 + 8290) * 6
manifest = json.loads((REPO / 'ci/lean/contributions/relative-moving-sections-0d075.json').read_bytes())
owned = set(manifest['roots'] + manifest['audits'])
assert len(owned) == 12
for relative, row in parts.items():
    assert not any(relative.startswith(module.replace('.', '/') + '.') for module in owned)
    p = Path(row['path'])
    observed = d['verified_file_metadata'][str(p)]
    assert observed['sha256'] == row['sha256']
    stat = p.stat()
    assert (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns) == (
        observed['device'], observed['inode'], observed['bytes'], observed['mtime_ns']), str(p)

# Namespace must be wholly ours and absent; never replace an existing file or link.
NS.mkdir(parents=True, exist_ok=False)
links = {}
for relative, row in sorted(parts.items()):
    destination = NS / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.symlink_to(row['path'])
    assert destination.is_symlink() and os.readlink(destination) == row['path']
    stat = destination.stat()
    checked = d['verified_file_metadata'][row['path']]
    assert (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns) == (
        checked['device'], checked['inode'], checked['bytes'], checked['mtime_ns'])
    links[relative] = {'target': row['path'], **checked}

package_names = [p['name'] for p in json.loads((REPO / 'lake-manifest.json').read_bytes())['packages']]
env = {'LEAN_PATH': str(NS) + os.pathsep + str(TOOLCHAIN / 'lib/lean'),
       'LEAN_SRC_PATH': os.pathsep.join([str(REPO), *[str(PACKAGES / p) for p in package_names],
                                        str(TOOLCHAIN / 'src/lean')]),
       'JAIN_REAL_LEAN': str(TOOLCHAIN / 'bin/lean'), 'LEAN': str(TOOLCHAIN / 'bin/lean')}
configs = {name: hashlib.sha256((REPO / name).read_bytes()).hexdigest()
           for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                        'tools/lean/ci.py', 'ci/lean/contributions/relative-moving-sections-0d075.json']}
owned_sources = {m: hashlib.sha256((REPO / (m.replace('.', '/') + '.lean')).read_bytes()).hexdigest()
                 for m in sorted(owned)}
result = {'schema': 'jain-0d075-exact-symlink-namespace/v1', 'namespace': str(NS),
          'qualification': str(REPORT), 'qualification_sha256': REPORT_SHA,
          'requirements_sha256': d['requirements_sha256'], 'external_inventory_sha256': d['external_inventory_sha256'],
          'compiler': str(TOOLCHAIN / 'bin/lean'), 'compiler_sha256': d['compiler_sha256'],
          'platform': platform.system(), 'architecture': platform.machine(),
          'project_modules': 2456, 'external_modules': 8290, 'symlinks': len(links),
          'copied_artifact_bytes': 0, 'compiler_invoked': False,
          'source_commit_recorded_elsewhere': 'ef8e08d8f6918e0fa2285c1ad0713dc47acfab21; subsequent documentation-only heads preserve these owned source hashes',
          'owned_roots_excluded': sorted(owned), 'owned_source_sha256': owned_sources,
          'configs_sha256': configs, 'environment': env, 'links': links,
          'created_unix': time.time(),
          'acceptance': 'Exact dependencies only. No owned-root compiler/audit/mathematical acceptance.'}
path = BASE / 'namespace-recovered-manifest.json'
path.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
sha = hashlib.sha256(path.read_bytes()).hexdigest()
summary = {k: v for k, v in result.items() if k != 'links'}
summary['manifest_path'] = str(path)
summary['manifest_sha256'] = sha
summary['manifest_bytes'] = path.stat().st_size
summary['meminfo'] = {line.split(':')[0]: line.split(':', 1)[1].strip()
                      for line in Path('/proc/meminfo').read_text().splitlines()
                      if line.split(':')[0] in ['MemTotal', 'MemAvailable', 'Shmem', 'SwapTotal', 'SwapFree']}
summary['filesystem'] = {}
for location in ['/tmp', '/workspace', '/workspace/library-files']:
    s = os.statvfs(location)
    summary['filesystem'][location] = {'capacity': s.f_blocks * s.f_frsize,
                                        'available': s.f_bavail * s.f_frsize}
(BASE / 'namespace-recovered-summary.json').write_text(json.dumps(summary, indent=2, sort_keys=True)+'\n')
print(json.dumps({k: summary[k] for k in ['namespace', 'project_modules', 'external_modules', 'symlinks',
                                       'copied_artifact_bytes', 'manifest_path', 'manifest_sha256',
                                       'manifest_bytes', 'meminfo', 'filesystem']}, indent=2))
