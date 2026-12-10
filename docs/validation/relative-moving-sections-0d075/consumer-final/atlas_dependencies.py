#!/usr/bin/env python3
"""Admit exactly 22 original dependency families, without invoking Lean or writing Git."""
import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import tarfile
import zipfile

import transport

EXTENSION_SHA = '3bf880dc43994715f7fe97623a9e43a01cb5cda38462c2c5fb1115d974cad590'
TRANSPORT_SHA = 'f41f0556113c2fa4f0d85437815dca410ebb0cea060c8f09bb81ec1e35ff3440'
PINS_SHA = '610bd0d6b6239e6d50f58e02c5092fc3435d78a21b42255fba70caa21c3f50d1'
require = transport.require


class ReadOnlyGithub(transport.Github):
    def call(self, path, payload=None, missing_ok=False):
        require(payload is None, 'Dependency admission forbids every GitHub write')
        return super().call(path, payload=None, missing_ok=missing_ok)


def checked_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=unique)


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as output:
        output.write(data)


def write(path, value):
    save(path, transport.canonical(value))


def load_extension(path, baseline, owned, proof, manifest):
    require(transport.digest_file(Path(transport.__file__)) == TRANSPORT_SHA,
            'Reviewed transport changed')
    raw = path.read_bytes()
    require(transport.sha256(raw) == EXTENSION_SHA, 'Exact extension bytes changed')
    extension = checked_json(raw)
    require(extension['schema'] == 'jain-0d075-compact-native-atlas-cohort-extension/v1' and
            extension['source_commit'] == proof and extension['owned_sources'] == owned and
            extension['contribution_sha256'] == transport.digest_file(manifest) and
            extension['baseline_requirements_sha256'] == transport.REQUIREMENTS,
            'Extension source/manifest/baseline identity differs')
    modules = extension['additional_modules']
    external = extension['additional_external_boundaries']
    require(len(modules) == 22 and len(external) == 2 and
            not (set(modules) & set(baseline['selected_modules'])) and
            not (set(external) & set(baseline['external_boundaries'])) and
            not (set(owned) & (set(modules) | set(baseline['selected_modules']))),
            'Extension overlaps an existing or fresh-owned namespace')
    require({label: sum(row['origin'] == label for row in modules.values())
             for label in ('EXT17', 'EXT2', 'EXT3')} == {'EXT17': 17, 'EXT2': 2, 'EXT3': 3},
            'The exact original family origin partition differs')
    selected = copy.deepcopy(baseline['selected_modules'])
    parts = copy.deepcopy(baseline['expected_artifacts'])
    boundaries = copy.deepcopy(baseline['external_boundaries'])
    for module, row in modules.items():
        require(module.startswith('JainFirst.') and
                set(row['expected_artifacts']) == set(transport.SUFFIXES),
                'Invalid additional project family')
        selected[module] = {key: row[key] for key in
                            ('origin', 'source_sha256', 'receipt_sha256', 'warningAsError')}
        selected[module]['receipt'] = row['receipt_member']
        parts[module] = row['expected_artifacts']
    for module, row in external.items():
        require(module.startswith('TauCeti.') and
                row['revision'] == 'aa3cfad1274c06cff25f2b58848498b3c3f68d0f' and
                set(row['artifacts']) == set(transport.SUFFIXES),
                'Invalid additional external family')
        boundaries[module] = {key: row[key] for key in ('artifacts', 'source_sha256')}
        parts[module] = row['artifacts']
    require(len(selected) == 2478 and len(boundaries) == 1055 and
            sum(len(row) for row in parts.values()) == 21198,
            'Complete baseline-plus-extension inventory differs')
    req = {'schema': 'jain-0d075-compact-atlas-exact-composed-cohort/v1',
           'baseline_requirements_sha256': transport.REQUIREMENTS,
           'extension_sha256': EXTENSION_SHA, 'blockers': [], 'conflicts': [], 'errors': [],
           'selected_modules': selected, 'expected_artifacts': parts,
           'external_boundaries': boundaries, 'project_modules': len(selected),
           'external_boundary_modules': len(boundaries), 'expected_artifact_parts': 21198,
           'owned_origins': sorted(owned),
           'status': 'Exact hash constraints only; actual physical/source/recipe admission is mandatory'}
    return extension, req, raw


def inspect_packet(api, archive, pin, work, evidence, label, modules):
    """Consume complete gzip, hash every raw TAR member, extract only exact selected bytes."""
    require(transport.digest_file(archive) == pin['tar_sha256'], 'Packet gzip bytes differ')
    work.mkdir()
    raw = work / 'evidence.tar'
    h, count = hashlib.sha256(), 0
    with gzip.open(archive, 'rb') as source, raw.open('xb') as output:
        for block in iter(lambda: source.read(1024 * 1024), b''):
            count += len(block)
            require(count <= pin['raw_tar_bytes'] <= 96 * 1024 * 1024,
                    'Packet raw TAR exceeds its exact bound')
            h.update(block)
            output.write(block)
    require(count == pin['raw_tar_bytes'] and h.hexdigest() == pin['raw_tar_sha256'],
            'Complete packet TAR/footer identity differs')
    selected = {}
    for module, row in modules.items():
        selected[row['receipt_member']] = row['receipt_member_identity']
        selected[row['log_member']] = row['log_member_identity']
        for suffix, digest in row['expected_artifacts'].items():
            selected[row['artifact_member_stem'] + suffix] = {'sha256': digest}
    require(len(selected) == 8 * len(modules), 'Selected packet member collision')
    members, retained, seen = {}, {}, set()
    index = None
    metadata = {'member-inventory.json', 'status.json', 'transfer-verification.json',
                'record-reconciliation.json', 'transfer-spec.json', 'transfer-requirements.json',
                'source-closure-selected.json', 'selected-historical-inventory.json'}
    with tarfile.open(raw, 'r:') as tar:
        for member in tar:
            path = transport.safe_name(member.name)
            require(member.name not in seen and path.parts[0] == 'evidence' and
                    member.isfile() and 0 <= member.size <= 96 * 1024 * 1024,
                    'Unsafe, duplicate, or nonregular dependency packet member')
            seen.add(member.name)
            name = path.relative_to('evidence').as_posix()
            target = None
            if name in selected:
                target = work / 'selected' / name
            elif name in metadata:
                target = evidence / 'dependency-packets' / label / name
            if target is not None:
                target.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as source:
                if target is None:
                    size, checksum = transport.scan_stream(api, source)
                else:
                    with target.open('xb') as output:
                        size, checksum = transport.scan_stream(api, source, output)
            require(size == member.size, 'Truncated dependency packet member')
            members[name] = {'bytes': size, 'sha256': checksum}
            if name in selected:
                require(checksum == selected[name]['sha256'] and
                        ('bytes' not in selected[name] or size == selected[name]['bytes']),
                        'Selected original record/output bytes differ')
                retained[name] = target
            if name == 'member-inventory.json':
                require(checksum == pin['member_inventory_sha256'], 'Packet member index differs')
                index = checked_json(target.read_bytes())
    require(len(members) == pin['members'] and set(retained) == set(selected) and index is not None,
            'Incomplete exact dependency packet')
    require(index['files'] == {k: v for k, v in members.items() if k != 'member-inventory.json'},
            'Full original packet member hashes differ')
    write(evidence / 'dependency-packets' / label / 'physical-review.json', {
        'archive_sha256': pin['tar_sha256'], 'raw_tar_sha256': h.hexdigest(),
        'raw_tar_bytes': count, 'members': members, 'selected_members': sorted(retained),
        'complete_gzip_footer': True, 'compiler_invoked': False,
        'scope': 'Original bytes only; consumer source/compiler/input checks remain mandatory'})
    return retained


def restore_packets(spec_path, extension, downloads, evidence):
    require(transport.HEX64.fullmatch(PINS_SHA) is not None,
            'The three-family provider result is still pending; admission is disabled')
    raw = spec_path.read_bytes()
    require(transport.sha256(raw) == PINS_SHA, 'Frozen dependency transport pins differ')
    pins = checked_json(raw)
    require(pins['schema'] == 'jain-0d075-compact-atlas-dependency-packets/v1' and
            pins['extension_sha256'] == EXTENSION_SHA and
            set(pins['packets']) == {'EXT17', 'EXT2', 'EXT3'},
            'Dependency packet specification differs')
    save(evidence / 'dependency-packet-pins.json', raw)
    api = ReadOnlyGithub(os.environ['GH_TOKEN'])
    producers, stage_paths = {}, {}
    for label, pin in sorted(pins['packets'].items()):
        modules = {m: row for m, row in extension['additional_modules'].items()
                   if row['origin'] == label}
        if label == 'EXT2':
            manifest_raw = api.blob(pin['manifest_git_blob'])
            require(transport.sha256(manifest_raw) == pin['manifest_sha256'],
                    'Original two-family part manifest differs')
            save(evidence / 'dependency-packets' / label / 'parts-manifest.json', manifest_raw)
            manifest = checked_json(manifest_raw)
            require(manifest['archive_sha256'] == pin['tar_sha256'] and
                    manifest['archive_bytes'] == 420432 and len(manifest['parts']) == 7,
                    'Two-family archive identity differs')
            archive = downloads / 'EXT2.tar.gz'
            with archive.open('xb') as output:
                for i, part in enumerate(manifest['parts']):
                    require(part['index'] == i, 'Part ordering differs')
                    data = api.blob(part['git_blob_sha1'])
                    require(len(data) == part['bytes'] and transport.sha256(data) == part['sha256'],
                            'Actual Git chunk bytes differ')
                    output.write(data)
            require(archive.stat().st_size == manifest['archive_bytes'],
                    'Reconstructed two-family archive size differs')
        else:
            provider_zip = downloads / (label + '.zip')
            provider = api.download(pin, provider_zip)
            write(evidence / 'dependency-packets' / label / 'provider.json', provider)
            archive = downloads / (label + '.tar.gz')
            with zipfile.ZipFile(provider_zip) as z:
                require(len(z.infolist()) == 2 and
                        sorted(z.namelist()) == ['evidence.sha256', 'evidence.tar.gz'] and
                        z.getinfo('evidence.sha256').file_size <= 4096,
                        'Exact subset-provider ZIP inventory differs')
                require(z.read('evidence.sha256').decode('ascii').split()[0] == pin['tar_sha256'],
                        'Subset-provider checksum sidecar differs')
                with z.open('evidence.tar.gz') as source, archive.open('xb') as output:
                    shutil.copyfileobj(source, output, 1024 * 1024)
        retained = inspect_packet(api, archive, pin, downloads / (label + '-verified'),
                                  evidence, label, modules)
        producer = downloads / (label + '-records')
        for module, row in modules.items():
            for kind, member in [('receipts', row['receipt_member']), ('logs', row['log_member'])]:
                target = producer / kind / (module + ('.json' if kind == 'receipts' else '.log'))
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(retained[member], target)
            for suffix in transport.SUFFIXES:
                relative = module.replace('.', '/') + suffix
                require(relative not in stage_paths, 'Duplicate extension output path')
                stage_paths[relative] = retained[row['artifact_member_stem'] + suffix]
        producers[label] = producer
        print('Authenticated exact dependency packet ' + label + ' (' + str(len(modules)) + ' families)',
              flush=True)
    require(len(stage_paths) == 132, 'Full additional family output inventory differs')
    return producers, stage_paths
