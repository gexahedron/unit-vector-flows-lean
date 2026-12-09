#!/usr/bin/env python3
"""Authenticate the 12 additional cache parts and prepare the combined cohort.

No network mutations or compiler invocation. GitHub connector results supply
provider catalogs and downloaded ZIPs. Every adoption still requires the
consumer's full source/import-byte gate, including external packages/builtins.
"""
from __future__ import annotations

import argparse
import errno
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import sys
import tempfile
import time
import urllib.request
import zipfile

ROOT = Path('/workspace/library-files/jain-d032-local/old-cohort-extra-transfer')
REPO = Path('/home/agent/jain-d032/repo')
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
RUN = 48360512330
ATTEMPT = 1
HEAD = '918bc39ef01b72315e72b6cdc28bf2a54acd83f4'
PART_COUNT = 12
PART_LIMIT = 64 * 1024**2
RESERVE = 2 * 1024**2
CONTROL_SHA = 'f5e7aec701ddfe72899a85995ba2bde639de4065a9ae5904f1f4c3f91bd3cdca'
CONTROL_BYTES = 18144236
ENVELOPE_SHA = 'f4aeff91d056c7e8d5bedb89cc98a59d05be5f81479b9ac64e120ab487376e90'
PACKED_SHA = 'decc35f8785a7a532357496fdf11a64a6cb3cb27e451b351e1dcffbd1aec1eed'
PACKED_BYTES = 2827875
EXTRACTOR_SHA = 'cdc064a0da386552a900c8904c0706ba1985030019bd4734e725f7f764859539'
ORIGINAL_RUN = 47831765399
ORIGINAL_ARTIFACT = 16066917724
ORIGINAL_ZIP_SHA = 'b9c0e78adce59583666252ee0e691048581b9145903b2897cf7c8686da0f672d'
ORIGINAL_TAR_SHA = 'd9ad49e039532857e4afae0b4cfd5ead82106b2ea4912687a06859a912084890'
INVENTORY_SHA = '2a920c9c2892e0eaa0895ebc8a3f9edb141049f067e4d0d8b3de18a2b769f51f'
ARCHIVE_JSON_SHA = '1cd121dd0065fb379844e82eeecaf54fa764d91f778184535685ee22e6d9e13a'
PROOF_SOURCE = '653507215f907fd3bca795e79e83d4c6719d45c5'
PRODUCER_HEAD = 'ef7f7cd697601be0dc69541ea4a6e9b239d5f9e6'
ACTION = 'ordinary-low-dimensional-compactification--boundary-interior-charts'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def canonical(name):
    path = PurePosixPath(name)
    return not path.is_absolute() and '..' not in path.parts and path.as_posix() == name and '\\' not in name


def write_new(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = value if isinstance(value, bytes) else encode(value)
    with path.open('xb') as output:
        output.write(data)


def load_control():
    directory = ROOT / 'control'
    envelope = directory / 'envelope.json'
    packed = directory / 'control.json.gz'
    if not envelope.exists():
        directory.mkdir(parents=True, exist_ok=True)
        source_envelope = REPO / 'ci/lean/native-interior-cache-extra-d032.json'
        source_packed = REPO / 'ci/lean/native-interior-cache-extra-d032.control.json.gz'
        require(sha(source_envelope) == ENVELOPE_SHA and sha(source_packed) == PACKED_SHA,
                'Reviewed repository control is no longer available unchanged')
        write_new(envelope, source_envelope.read_bytes())
        write_new(packed, source_packed.read_bytes())
    require(sha(envelope) == ENVELOPE_SHA and packed.stat().st_size == PACKED_BYTES and sha(packed) == PACKED_SHA,
            'Local reviewed control snapshot differs')
    with gzip.open(packed, 'rb') as stream:
        raw = stream.read(CONTROL_BYTES + 1)
    require(len(raw) == CONTROL_BYTES and hashlib.sha256(raw).hexdigest() == CONTROL_SHA,
            'Raw control checksum differs')
    control = json.loads(raw)
    require(control['expected_parts'] == PART_COUNT and len(control['cohort_modules']) == 3345,
            'Unexpected reviewed cohort/part count')
    return control


def assignments(control):
    """Independent reproduction of reviewed module-group partitioning."""
    assigned, sizes, modules = {}, {1: 0, 2: 0}, {1: [], 2: []}
    part = 2
    for module in control['module_order']:
        record = control['cohort_modules'][module]
        names = [record['receipt_member'], record['log_member'], *record['history_members']]
        names.extend(output['member'] for output in record['outputs'].values()
                     if output['member'] in control['selected_members'])
        names = [name for name in dict.fromkeys(names) if name not in assigned]
        amount = sum(control['selected_members'][name]['bytes'] for name in names)
        require(amount <= PART_LIMIT - RESERVE, 'Oversized reviewed module group')
        if sizes[part] + amount > PART_LIMIT - RESERVE:
            part += 1
            sizes[part], modules[part] = 0, []
        for name in names:
            assigned[name] = part
        sizes[part] += amount
        modules[part].append(module)
    for name in sorted(set(control['selected_members']) - set(assigned)):
        require(control['selected_members'][name]['role'] == 'producer-marker', 'Unassigned reviewed member')
        assigned[name] = 1
        sizes[1] += control['selected_members'][name]['bytes']
    require(max(sizes) == PART_COUNT and set(assigned) == set(control['selected_members']),
            'Reviewed partition is not exactly complete')
    return assigned, modules


def provider_artifact(catalog_path, part):
    require(RUN > 0 and len(HEAD) == 40 and all(c in '0123456789abcdef' for c in HEAD),
            'The extra producer must be pinned before any artifact reception')
    catalog = json.loads(catalog_path.read_text())
    rows = catalog.get('artifacts', catalog.get('structuredContent', {}).get('artifacts'))
    require(isinstance(rows, list), 'Missing provider artifact list')
    name = f'native-interior-cache-d032-extra-part{part:02d}'
    matches = [row for row in rows if row['name'] == name]
    require(len(matches) == 1, 'Provider catalog omits or duplicates the requested artifact')
    row = matches[0]
    require(not row['expired'] and row['workflow_run']['id'] == RUN and
            row['workflow_run']['head_sha'] == HEAD and
            row['workflow_run']['head_branch'] == 'codex/paper-frontier-20261209-d032' and
            row['workflow_run']['repository_id'] == row['workflow_run']['head_repository_id'] == 1477884363,
            'Provider artifact repository/head/run identity differs')
    require(row['digest'].startswith('sha256:') and len(row['digest']) == 71 and
            0 < row['size_in_bytes'] <= 96 * 1024**2, 'Invalid bounded provider artifact digest/size')
    return row


def download(request_path):
    """The request URL must come from the GitHub connector's file reference."""
    request = json.loads(request_path.read_text())
    part = request['part']
    provider = provider_artifact(Path(request['provider_catalog']), part)
    require(request['artifact_id'] == provider['id'], 'Connector artifact differs from provider catalog')
    target = ROOT / 'downloads' / f'part{part:02d}-{provider["id"]}.zip'
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        require(target.stat().st_size == provider['size_in_bytes'] and sha(target) == provider['digest'][7:],
                'Existing downloaded ZIP differs')
        return target
    require(shutil.disk_usage(ROOT).free > provider['size_in_bytes'] + PART_LIMIT + 128 * 1024**2,
            'Insufficient owned block disk for bounded download and extraction')
    pending = target.with_suffix('.zip.pending')
    require(not pending.exists(), 'An unfinished owned download needs inspection')
    digest, count = hashlib.sha256(), 0
    with urllib.request.urlopen(request['url'], timeout=120) as source, pending.open('xb') as output:
        while block := source.read(1024 * 1024):
            count += len(block)
            require(count <= provider['size_in_bytes'], 'Connector download exceeds provider size')
            digest.update(block)
            output.write(block)
    require(count == provider['size_in_bytes'] and digest.hexdigest() == provider['digest'][7:],
            'Connector ZIP checksum or byte length differs')
    pending.replace(target)
    write_new(ROOT / 'download-records' / f'part{part:02d}.json',
              {'artifact_id': provider['id'], 'part': part, 'bytes': count, 'sha256': digest.hexdigest(),
               'connector_file_id': request.get('file_id'), 'provider_catalog_sha256': sha(request['provider_catalog'])})
    request_path.unlink()
    return target


def validate_manifest(manifest, part, control, assigned, modules):
    expected = {
        'schema': 'native-interior-d032-cache-transfer-part/v1',
        'acceptance': 'dependency-candidate-transport-only', 'action': ACTION,
        'part': part, 'total_parts': PART_COUNT, 'producer_run': ORIGINAL_RUN,
        'producer_artifact': ORIGINAL_ARTIFACT, 'producer_head': PRODUCER_HEAD,
        'proof_source': PROOF_SOURCE, 'original_zip_sha256': ORIGINAL_ZIP_SHA,
        'original_tar_sha256': ORIGINAL_TAR_SHA, 'original_inventory_sha256': INVENTORY_SHA,
        'control_sha256': CONTROL_SHA, 'control_envelope_sha256': ENVELOPE_SHA,
        'compressed_control_sha256': PACKED_SHA, 'extractor_sha256': EXTRACTOR_SHA,
        'max_part_bytes': PART_LIMIT, 'checkout_commit': HEAD,
        'tranche': 'additional-compiled-companions',
        'previous_tranche': control['previous_tranche'], 'extra_tranche': control['extra_tranche'],
    }
    require(all(manifest.get(key) == value for key, value in expected.items()),
            'Part manifest does not bind the reviewed original donor/control/extractor')
    run = manifest['transfer_run']
    require(str(run['GITHUB_RUN_ID']) == str(RUN) and str(run['GITHUB_RUN_ATTEMPT']) == str(ATTEMPT) and
            run['GITHUB_SHA'] == run['GITHUB_WORKFLOW_SHA'] == HEAD, 'Part transfer execution identity differs')
    expected_members = {name: control['selected_members'][name] for name, n in assigned.items() if n == part}
    require(manifest['members'] == expected_members and manifest['modules'] == modules[part],
            'Part member/module partition differs from reviewed control')
    expected_checks = {}
    for module in modules[part]:
        record = control['cohort_modules'][module]
        expected_checks[module] = {
            'receipt_sha256': control['selected_members'][record['receipt_member']]['sha256'],
            'original_inputs_sha256': record['original_inputs_sha256'],
            'project_import_modules': record['project_import_modules'],
            'source_sha256': control['project_sources_sha256'][module],
            'compiler_sha256': control['compiler_sha256'],
            'status': 'historical-receipt-and-cohort-tuples-verified',
        }
    require(manifest['receipt_checks'] == expected_checks, 'Part receipt-check records differ from reviewed control')
    if part == 1:
        fixed_metadata = {
            'metadata/inventory.json': INVENTORY_SHA, 'metadata/archive.json': ARCHIVE_JSON_SHA,
            'metadata/control.json': CONTROL_SHA, 'metadata/control-envelope.json': ENVELOPE_SHA,
            'metadata/control.json.gz': PACKED_SHA, 'metadata/extractor.py': EXTRACTOR_SHA,
            'metadata/previous-control-envelope.json': '791d33adf4a1d437482cd02865d32164482399f227d0f0b8dfa94f3fae80962e',
            'metadata/previous-control.json.gz': 'c08730a6d9dcda6916b7b41e1bcca5da2194d318b36ff55bb00293878ccceb53',
            'metadata/previous-extractor.py': '6e2a6654c02abb97142f7197124aa7e67c6664bc16a97be0f57ab5078db48a69',
            'metadata/previous-reception.json': 'f9bad59b0782432624379da047ad63e3a7aadf78059909142536362c5b4a1671',
        }
        require(set(manifest['metadata_files']) == set(fixed_metadata) |
                {'metadata/provider.json', 'metadata/provider-run.json', 'metadata/previous-provider-run.json', 'metadata/previous-provider-artifacts.json'}, 'Unexpected transfer metadata files')
        require(all(manifest['metadata_files'][name]['sha256'] == value for name, value in fixed_metadata.items()),
                'Part metadata source pins differ')
    else:
        require(manifest['metadata_files'] == {}, 'Metadata leaked outside part01')


def verify_part_directory(directory, manifest):
    expected = {'members/' + name: row for name, row in manifest['members'].items()}
    expected.update(manifest['metadata_files'])
    actual = {str(path.relative_to(directory)) for path in directory.rglob('*') if path.is_file()}
    require(actual == set(expected) | {'part.json'}, 'Materialized part file inventory differs')
    size = 0
    for name, row in expected.items():
        path = directory / name
        require(not path.is_symlink() and path.stat().st_size == row['bytes'] and sha(path) == row['sha256'],
                f'Materialized part bytes differ: {name}')
        size += row['bytes']
    require(size == manifest['payload_bytes'] and size + (directory / 'part.json').stat().st_size <= PART_LIMIT,
            'Materialized part exceeds its reviewed uncompressed byte budget')


def receive(catalog_path, zip_path, part, discard_zip=False):
    require(1 <= part <= PART_COUNT, 'Invalid part number')
    control = load_control()
    assigned, modules = assignments(control)
    provider = provider_artifact(catalog_path, part)
    require(zip_path.is_file() and not zip_path.is_symlink() and
            zip_path.stat().st_size == provider['size_in_bytes'] and sha(zip_path) == provider['digest'][7:],
            'Downloaded ZIP differs from immutable provider digest/size')
    target = ROOT / 'parts' / f'part{part:02d}'
    require(not target.exists(), 'Part already materialized; use verify-all instead of overwriting')
    target.parent.mkdir(parents=True, exist_ok=True)
    pending = target.with_name(target.name + '.pending')
    require(not pending.exists(), 'An unfinished extraction requires inspection')
    with zipfile.ZipFile(zip_path) as archive:
        entries = archive.infolist()
        names = [entry.filename for entry in entries]
        require(len(names) == len(set(names)) and 'part.json' in names and
                sum(entry.file_size for entry in entries) <= PART_LIMIT, 'Unsafe ZIP inventory or size')
        for entry in entries:
            require(canonical(entry.filename) and not entry.is_dir() and
                    not stat.S_ISLNK(entry.external_attr >> 16), 'ZIP contains a link, directory, or unsafe path')
        require(archive.getinfo('part.json').file_size <= PART_LIMIT, 'Oversized part manifest')
        raw_manifest = archive.read('part.json')
        manifest = json.loads(raw_manifest)
        validate_manifest(manifest, part, control, assigned, modules)
        expected = {'members/' + name: row for name, row in manifest['members'].items()}
        expected.update(manifest['metadata_files'])
        require(set(names) == set(expected) | {'part.json'}, 'ZIP member partition differs from reviewed manifest')
        require(sum(row['bytes'] for row in expected.values()) == manifest['payload_bytes'] and
                manifest['payload_bytes'] + len(raw_manifest) <= PART_LIMIT, 'Manifest part byte count differs')
        pending.mkdir()
        for entry in entries:
            if entry.filename == 'part.json':
                write_new(pending / 'part.json', raw_manifest)
                continue
            row = expected[entry.filename]
            require(entry.file_size == row['bytes'], 'ZIP entry size differs from manifest')
            path = pending / entry.filename
            path.parent.mkdir(parents=True, exist_ok=True)
            hasher, count = hashlib.sha256(), 0
            with archive.open(entry) as source, path.open('xb') as output:
                while block := source.read(1024 * 1024):
                    count += len(block)
                    require(count <= row['bytes'], 'ZIP entry exceeds expected size')
                    hasher.update(block)
                    output.write(block)
            require(count == row['bytes'] and hasher.hexdigest() == row['sha256'],
                    f'ZIP entry checksum differs: {entry.filename}')
    pending.replace(target)
    receipt = {'schema': 'd032-received-cache-part/v1', 'status': 'transported-part-verified',
               'acceptance': 'no-proof-or-dependency-acceptance', 'part': part,
               'provider_artifact': provider, 'provider_catalog_sha256': sha(catalog_path),
               'manifest_sha256': hashlib.sha256(raw_manifest).hexdigest(),
               'payload_bytes': manifest['payload_bytes'], 'directory': str(target)}
    write_new(ROOT / 'received' / f'part{part:02d}.json', receipt)
    if discard_zip:
        require(zip_path.resolve().parent == (ROOT / 'downloads').resolve(), 'Refusing to delete an unowned ZIP')
        zip_path.unlink()
    print(json.dumps({'part': part, 'artifact': provider['id'], 'status': receipt['status'],
                      'payload_bytes': manifest['payload_bytes']}, indent=2))


def verify_all():
    control = load_control()
    assigned, modules = assignments(control)
    seen, artifact_ids, part_records = set(), set(), []
    for number in range(1, PART_COUNT + 1):
        directory = ROOT / 'parts' / f'part{number:02d}'
        manifest = json.loads((directory / 'part.json').read_text())
        receipt_path = ROOT / 'received' / f'part{number:02d}.json'
        receipt = json.loads(receipt_path.read_text())
        require(sha(directory / 'part.json') == receipt['manifest_sha256'], 'Received manifest changed')
        validate_manifest(manifest, number, control, assigned, modules)
        verify_part_directory(directory, manifest)
        provider = receipt['provider_artifact']
        require(provider['workflow_run']['id'] == RUN and provider['workflow_run']['head_sha'] == HEAD and
                provider['id'] not in artifact_ids, 'Cross-part provider identity collision')
        require(not (seen & set(manifest['members'])), 'Cross-part member duplication')
        seen.update(manifest['members'])
        artifact_ids.add(provider['id'])
        part_records.append({'part': number, 'artifact_id': provider['id'], 'zip_sha256': provider['digest'][7:],
                             'receipt_sha256': sha(receipt_path), 'manifest_sha256': receipt['manifest_sha256']})
    require(seen == set(control['selected_members']), 'Cross-part selected inventory is incomplete')
    metadata = ROOT / 'parts/part01/metadata'
    old_provider = json.loads((metadata / 'provider.json').read_text())
    old_run = json.loads((metadata / 'provider-run.json').read_text())
    require(old_provider['id'] == ORIGINAL_ARTIFACT and old_provider['digest'] == 'sha256:' + ORIGINAL_ZIP_SHA and
            old_provider['workflow_run']['id'] == ORIGINAL_RUN and
            old_provider['workflow_run']['head_sha'] == PRODUCER_HEAD and
            old_run['id'] == ORIGINAL_RUN and old_run['head_sha'] == PRODUCER_HEAD and old_run['conclusion'] == 'success',
            'Original archive provider/run binding differs')
    previous_receipt = json.loads((metadata / 'previous-reception.json').read_text())
    previous_run = json.loads((metadata / 'previous-provider-run.json').read_text())
    previous_catalog = json.loads((metadata / 'previous-provider-artifacts.json').read_text())
    previous_parts = previous_receipt['parts']
    previous_artifacts = {row['id']: row for row in previous_catalog['artifacts']}
    require(previous_run['id'] == 48351871373 and previous_run['run_attempt'] == 1 and
            previous_run['head_sha'] == 'ab51e47a13a69c559ec3d840c177962c724a9d50' and
            previous_run['status'] == 'completed' and previous_run['conclusion'] == 'success' and
            len(previous_parts) == len(previous_artifacts) == len(previous_catalog['artifacts']) == 37 and
            set(previous_artifacts) == {row['artifact_id'] for row in previous_parts},
            'First-tranche provider identity or inventory differs')
    for row in previous_parts:
        provider = previous_artifacts[row['artifact_id']]
        require(provider['name'] == f'native-interior-cache-d032-part{row["part"]:02d}' and
                provider['digest'] == 'sha256:' + row['zip_sha256'] and
                provider['workflow_run']['id'] == 48351871373 and
                provider['workflow_run']['head_sha'] == 'ab51e47a13a69c559ec3d840c177962c724a9d50',
                'First-tranche artifact binding differs in extra transport')
    report = {'schema': 'd032-complete-cache-transport/v1', 'status': 'all-12-extra-parts-authenticated',
              'acceptance': 'transport-only-external-and-imported-byte-gates-remain',
              'transfer_run': RUN, 'transfer_head': HEAD, 'control_sha256': CONTROL_SHA,
              'original_inventory_sha256': INVENTORY_SHA, 'extractor_sha256': EXTRACTOR_SHA,
              'selected_members': len(seen), 'parts': part_records,
              'selected_bytes': sum(row['bytes'] for row in control['selected_members'].values())}
    report['previous_tranche'] = control['previous_tranche']
    report['extra_tranche'] = control['extra_tranche']
    path = ROOT / 'complete-transport.json'
    if path.exists():
        require(json.loads(path.read_text()) == report, 'Existing complete transport record differs')
    else:
        write_new(path, report)
    return control, assigned, report


def assemble():
    control, assigned, transport = verify_all()
    for name, expected in control['configuration_sha256'].items():
        require(sha(REPO / name) == expected, 'Current repository configuration differs')
    for module, expected in control['project_sources_sha256'].items():
        require(sha(REPO / (module.replace('.', '/') + '.lean')) == expected,
                f'Current project source differs: {module}')
    final = ROOT / 'namespace'
    require(not final.exists(), 'Refusing to overwrite an existing cohort namespace')
    pending = ROOT / 'namespace.pending'
    require(not pending.exists(), 'An unfinished cohort namespace requires inspection')
    pending.mkdir()
    locations, methods = {}, {}
    for module, record in control['cohort_modules'].items():
        locations[module] = {}
        for suffix, output in record['outputs'].items():
            name, expected = output['member'], output['sha256']
            if name in assigned:
                source = ROOT / 'parts' / f'part{assigned[name]:02d}' / 'members' / name
                origin = 'transferred-verified-part'
            else:
                donor = control['local_donors'][name]
                source = Path(donor['resolved_path'])
                require(source.is_file() and source.stat().st_size == output['bytes'] and sha(source) == expected,
                        f'Current local donor does not match old cohort: {name}')
                origin = 'rehash-verified-local-donor'
            source = source.resolve(strict=True)
            relative = module.replace('.', '/') + suffix
            target = pending / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            try:
                os.link(source, target)
                method = 'hardlink'
            except OSError as error:
                if error.errno != errno.EXDEV:
                    raise
                target.symlink_to(source)
                method = 'symlink'
            methods[method] = methods.get(method, 0) + 1
            locations[module][suffix] = {'path': str(final / relative), 'sha256': expected,
                                         'bytes': output['bytes'], 'origin': origin,
                                         'source_path': str(source), 'link_method': method}
    pending.replace(final)
    index_path = ROOT / 'cohort-index.json'
    require(not index_path.exists(), 'Refusing to overwrite cohort handoff index')
    header = {'schema': 'd032-authenticated-old-cohort-index/v1',
              'acceptance': 'physical-combined3345-cohort-only-consumer-import-byte-gate-required',
              'transfer_run': RUN, 'transfer_head': HEAD, 'control_sha256': CONTROL_SHA,
              'inventory_path': str(ROOT / 'parts/part01/metadata/inventory.json'),
              'inventory_sha256': INVENTORY_SHA, 'transport_report': str(ROOT / 'complete-transport.json'),
              'transport_report_sha256': sha(ROOT / 'complete-transport.json'),
              'namespace': str(final), 'primary_modules': control['primary_modules'],
              'unresolved_external_at_planning': control['missing_external_modules'],
              'link_counts': methods, 'module_count': len(control['cohort_modules'])}
    with index_path.open('x') as output:
        prefix = json.dumps(header, sort_keys=True, indent=2)
        output.write(prefix[:-2] + ',\n  "modules": {\n')
        for number, (module, spec) in enumerate(control['cohort_modules'].items()):
            receipt_path = ROOT / 'parts' / f'part{assigned[spec["receipt_member"]]:02d}' / 'members' / spec['receipt_member']
            require(sha(receipt_path) == control['selected_members'][spec['receipt_member']]['sha256'],
                    'Original receipt bytes changed before handoff')
            receipt = json.loads(receipt_path.read_text())
            record = {'source_sha256': control['project_sources_sha256'][module],
                      'receipt': str(receipt_path), 'receipt_sha256': sha(receipt_path),
                      'source_and_imports': receipt['source_and_imports_after'],
                      'compiler_sha256': control['compiler_sha256'], 'outputs': locations[module]}
            output.write((',' if number else '') + '\n    ' + json.dumps(module) + ': ' + json.dumps(record, sort_keys=True))
        output.write('\n  }\n}\n')
    # Each module record occupies one physical line. Validate one at a time;
    # never materialize the complete source/import map for this large cohort.
    counted = set()
    in_modules = False
    with index_path.open() as stream:
        for line in stream:
            if line.strip() == '"modules": {':
                require(not in_modules, 'Duplicate streamed modules header')
                in_modules = True
                continue
            if not in_modules or not line.startswith('    "JainFirst.'):
                continue
            row = json.loads('{' + line.strip().removesuffix(',') + '}')
            require(len(row) == 1, 'Invalid streamed module record')
            module, record = next(iter(row.items()))
            require(module in control['cohort_modules'] and module not in counted and
                    record['source_sha256'] == control['project_sources_sha256'][module] and
                    set(record['outputs']) == set(SUFFIXES), 'Invalid streamed cohort module')
            counted.add(module)
    require(counted == set(control['cohort_modules']), 'Incomplete final cohort index')
    with index_path.open('rb') as stream:
        ending = b'  }\n}\n'
        stream.seek(-len(ending), 2)
        require(stream.read() == ending, 'Incomplete final JSON closing delimiters')
    index_path.chmod(0o444)
    write_new(ROOT / 'cohort-index-authentication.json',
              {'index': str(index_path), 'sha256': sha(index_path), 'bytes': index_path.stat().st_size,
               'scope': header['acceptance'], 'modules': len(control['cohort_modules']), 'link_counts': methods})
    print(json.dumps({'index': str(index_path), 'index_sha256': sha(index_path),
                      'modules': len(control['cohort_modules']), 'link_counts': methods,
                      'acceptance': header['acceptance']}, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('preflight')
    fetch = sub.add_parser('download')
    fetch.add_argument('request', type=Path)
    get = sub.add_parser('receive')
    get.add_argument('--catalog', type=Path, required=True)
    get.add_argument('--zip', type=Path, required=True)
    get.add_argument('--part', type=int, required=True)
    get.add_argument('--discard-verified-zip', action='store_true')
    sub.add_parser('verify-all')
    sub.add_parser('assemble')
    args = parser.parse_args()
    if args.command == 'preflight':
        control = load_control()
        assigned, _ = assignments(control)
        print(json.dumps({'run': RUN, 'head': HEAD, 'parts': PART_COUNT,
                          'members': len(assigned), 'cohort_modules': len(control['cohort_modules']),
                          'block_disk_free': shutil.disk_usage(ROOT).free}, indent=2))
    elif args.command == 'download':
        print(download(args.request))
    elif args.command == 'receive':
        receive(args.catalog, args.zip, args.part, args.discard_verified_zip)
    elif args.command == 'verify-all':
        _, _, report = verify_all()
        print(json.dumps({'status': report['status'], 'selected_members': report['selected_members']}, indent=2))
    elif args.command == 'assemble':
        assemble()


if __name__ == '__main__':
    main()
