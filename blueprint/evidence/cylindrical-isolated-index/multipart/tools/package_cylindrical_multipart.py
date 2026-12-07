#!/usr/bin/env python3
"""Create a new publication stage with explicit multipart transport for two files.

This changes only transport representations and the physical support inventory.
It does not execute the frozen stager/integrator or alter original producer files.
"""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil

from reconstruct_cylindrical_file import SCHEMA, MAX_PART, require, safe_rel, plain, fingerprint, info, verify_parts

SUPPORT = 'cylindrical-isolated-index'
BASE = 'blueprint/evidence/'
CERT = BASE + SUPPORT + '.json'
PREFIX = BASE + SUPPORT + '/'
ZIP = 'hosted-evidence.zip'
EXTERNAL = 'raw-hosted/ci-bootstrap/external-artifacts.json'
TARGETS = (ZIP, EXTERNAL)
sha = lambda raw: hashlib.sha256(raw).hexdigest()
encode = lambda obj: (json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=2) + '\n').encode()


def snapshot(root):
    result = {}
    require(plain(root).is_dir(), 'Missing input stage')
    for folder, dirs, names in os.walk(root, followlinks=False):
        for name in dirs:
            require(plain(Path(folder) / name).is_dir(), 'Unsafe directory')
        for name in names:
            path = Path(folder) / name
            result[safe_rel(path.relative_to(root).as_posix())] = fingerprint(path)
    return result


def write_new(path, raw):
    plain(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
    require(info(path) == {'sha256': sha(raw), 'bytes': len(raw)}, 'Written bytes differ')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', required=True, type=Path)
    parser.add_argument('--certificate-sha256', required=True)
    parser.add_argument('--output-stage', required=True, type=Path)
    parser.add_argument('--part-bytes', type=int, default=6291432)
    args = parser.parse_args()
    source, output = plain(args.stage), plain(args.output_stage)
    require(0 < args.part_bytes <= MAX_PART, 'Part size must be in 1..8MiB')
    require(not output.exists() and output.parent.is_dir() and not output.is_relative_to(source)
            and not source.is_relative_to(output), 'Use a new disjoint output stage')
    # This adapter only operates on the isolated pre-integration stage.
    require(not any((p / '.git').exists() for path in (source, output) for p in (path, *path.parents)),
            'Do not operate within a Git checkout')
    original = snapshot(source)
    cert_raw = (source / CERT).read_bytes()
    require(sha(cert_raw) == args.certificate_sha256, 'Original staged certificate differs')
    certificate = json.loads(cert_raw)
    require(certificate['status'] == 'accepted-exact-source'
            and certificate['schema'] == 'gexahedron.cylindrical-isolated-index-accepted/v1', 'Expected explicitly accepted staged wrapper')
    old_inventory_raw = (source / (PREFIX + 'publication-files.json')).read_bytes()
    old_inventory = json.loads(old_inventory_raw)
    require(old_inventory['schema'] == 'gexahedron.cylindrical-publication-files/v1'
            and old_inventory['referenceBase'] == 'this-file-directory', 'Unexpected original inventory schema')
    require(certificate['publication']['supportInventory'] == {'path': SUPPORT + '/publication-files.json', 'sha256': sha(old_inventory_raw)}, 'Original inventory binding differs')
    files = old_inventory['files']
    require(not any(p == 'multipart' or p.startswith('multipart/') for p in files), 'Reserved transport subtree occupied')
    for name, expected in files.items():
        require(info(source / (PREFIX + safe_rel(name))) == expected, 'Original support file differs: ' + name)
    referee = certificate['review']['sourceReferee']
    require(referee == SUPPORT + '-referee.md'
            and info(source / (BASE + referee))['sha256'] == certificate['review']['sourceRefereeSha256'], 'Final referee differs')
    expected_stage = {PREFIX + p for p in files} | {CERT, PREFIX + 'publication-files.json', BASE + referee}
    require(set(original) == expected_stage, 'Input must be the exact pre-integration publication stage')
    hosted = certificate['verification']['hosted']
    archive, external = hosted['archive'], hosted['externalFoundation']
    require(set(archive) == {'path', 'sha256', 'bytes'} and archive['path'] == SUPPORT + '/' + ZIP
            and {k: archive[k] for k in ('sha256', 'bytes')} == files[ZIP], 'Original hosted ZIP binding differs')
    require(external['inventoryPath'] == SUPPORT + '/' + EXTERNAL
            and external['inventorySha256'] == files[EXTERNAL]['sha256'], 'Original external inventory binding differs')
    require(certificate['publication']['originalPendingCandidate'] == {'path': SUPPORT + '/candidate.json', 'sha256': files['candidate.json']['sha256']}, 'Original pending candidate binding differs')
    tools = {}
    for name in ('package_cylindrical_multipart.py', 'reconstruct_cylindrical_file.py', 'cylindrical-multipart-transport-recipe.md'):
        path = plain(Path(__file__).parent / name)
        tools[name] = (path.read_bytes(), fingerprint(path))
    require(snapshot(source) == original, 'Input stage changed during preflight')

    output.mkdir()
    for name in sorted(original):
        if name == CERT or name == PREFIX + 'publication-files.json' or name in {PREFIX + x for x in TARGETS}:
            continue
        destination = output / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        with (source / name).open('rb') as src, destination.open('xb') as dst:
            shutil.copyfileobj(src, dst, 1024 * 1024)
        require(info(destination) == info(source / name), 'Copied file differs: ' + name)
    support = output / PREFIX
    provenance = {
        'certificate': ('multipart/provenance/certificate-before-transport.json', cert_raw),
        'inventory': ('multipart/provenance/publication-files-before-transport.json', old_inventory_raw),
    }
    for name, value in provenance.values():
        write_new(support / name, value)
    for name, (value, _) in tools.items():
        write_new(support / 'multipart/tools' / name, value)
    mappings = {}
    for relative in TARGETS:
        directory = support / 'multipart/files' / (relative + '.parts')
        directory.mkdir(parents=True)
        rows, offset, whole = [], 0, hashlib.sha256()
        with (source / (PREFIX + relative)).open('rb') as stream:
            while chunk := stream.read(args.part_bytes):
                index = len(rows) + 1
                name = f'part-{index:05d}.bin'
                write_new(directory / name, chunk)
                rows.append({'index': index, 'offset': offset, 'path': name,
                             'bytes': len(chunk), 'sha256': sha(chunk)})
                offset += len(chunk); whole.update(chunk)
        require({'sha256': whole.hexdigest(), 'bytes': offset} == files[relative], 'Original file changed while partitioning')
        manifest = {'schema': SCHEMA, 'operation': 'byte-concatenation', 'referenceBase': 'manifest-directory',
                    'originalPublicationPath': SUPPORT + '/' + relative, **files[relative],
                    'partBytes': args.part_bytes, 'parts': rows}
        manifest_raw = encode(manifest)
        write_new(directory / 'manifest.json', manifest_raw)
        require(verify_parts(directory / 'manifest.json', sha(manifest_raw)) == files[relative], 'Finished parts fail exact reconstruction')
        manifest_name = (directory / 'manifest.json').relative_to(support).as_posix()
        mappings[relative] = {**files[relative], 'role': 'hosted-provider-archive' if relative == ZIP else 'original-external-artifact-inventory',
                              'representation': SCHEMA, 'partsManifest': {'path': manifest_name, 'sha256': sha(manifest_raw)}}
    record = {'schema': 'gexahedron.cylindrical-publication-transport/v1', 'referenceBase': 'support-directory',
              'operation': 'lossless binary partition of exactly two explicitly named files', 'partBytes': args.part_bytes,
              'originalPendingCandidateSha256': files['candidate.json']['sha256'], 'reconstructedFiles': mappings,
              'historicalProvenance': {key: {'path': name, 'sha256': sha(value), 'originalReferenceBase': 'original evidence directory; preserved historical record, not a live relocated certificate'} for key, (name, value) in provenance.items()},
              'reconstructionHelper': {'path': 'multipart/tools/reconstruct_cylindrical_file.py', 'sha256': sha(tools['reconstruct_cylindrical_file.py'][0])},
              'scope': 'Original producer/candidate bytes, proof results, source/receipt/audit/Git identities and referee remain unchanged. Critical-text archive and every other file retain ordinary transport.'}
    record_raw = encode(record)
    write_new(support / 'multipart/transport.json', record_raw)
    physical = {name: info(support / name) for name in sorted(snapshot(support))}
    inventory = {**old_inventory, 'schema': 'gexahedron.cylindrical-publication-files/v2', 'files': physical,
                 'reconstructedFiles': mappings, 'transportManifest': {'path': 'multipart/transport.json', 'sha256': sha(record_raw)}}
    inventory_raw = encode(inventory)
    write_new(support / 'publication-files.json', inventory_raw)
    wrapper = copy.deepcopy(certificate)
    archive_out = wrapper['verification']['hosted']['archive']
    archive_out['originalPath'] = archive_out.pop('path')
    archive_out['representation'] = SCHEMA
    archive_out['partsManifest'] = {'path': SUPPORT + '/' + mappings[ZIP]['partsManifest']['path'], 'sha256': mappings[ZIP]['partsManifest']['sha256']}
    external_out = wrapper['verification']['hosted']['externalFoundation']
    external_out['inventoryOriginalPath'] = external_out.pop('inventoryPath')
    external_out['inventoryRepresentation'] = SCHEMA
    external_out['inventoryPartsManifest'] = {'path': SUPPORT + '/' + mappings[EXTERNAL]['partsManifest']['path'], 'sha256': mappings[EXTERNAL]['partsManifest']['sha256']}
    wrapper['publication']['supportInventory']['sha256'] = sha(inventory_raw)
    require('transport' not in wrapper['publication'], 'Already transported certificate')
    wrapper['publication']['transport'] = {'path': SUPPORT + '/multipart/transport.json', 'sha256': sha(record_raw),
                                         'convertedOriginalLocators': 2, 'originalStagedCertificateSha256': sha(cert_raw),
                                         'meaning': 'The original stager rebound24 locators; two large-file locators are now explicitly reconstructed from binary parts. Root must approve this final wrapper hash separately.'}
    restored = copy.deepcopy(wrapper)
    restored['verification']['hosted']['archive'] = copy.deepcopy(archive)
    restored['verification']['hosted']['externalFoundation'] = copy.deepcopy(external)
    restored['publication']['supportInventory'] = copy.deepcopy(certificate['publication']['supportInventory'])
    del restored['publication']['transport']
    require(restored == certificate, 'Undeclared proof/certificate change')
    require(set(snapshot(support)) == set(physical) | {'publication-files.json'}, 'Uninventoried physical output')
    for name, expected in physical.items():
        require(info(support / name) == expected, 'Published physical file changed: ' + name)
    require(snapshot(source) == original, 'Original stage changed')
    for name, (value, old) in tools.items():
        path = Path(__file__).parent / name
        require(fingerprint(path) == old and path.read_bytes() == value, 'Transport recipe changed')
    wrapper_raw = encode(wrapper)
    write_new(output / CERT, wrapper_raw)  # Final acceptance locator is written last.
    print(json.dumps({'certificate': str(output / CERT), 'certificateSha256': sha(wrapper_raw),
                      'originalStagedCertificateSha256': sha(cert_raw), 'supportInventorySha256': sha(inventory_raw),
                      'transportManifestSha256': sha(record_raw), 'reconstructedFiles': mappings,
                      'physicalSupportFiles': len(physical), 'originalStageChanged': False,
                      'proofOrIntegrationActionsStarted': 0}, indent=2))


if __name__ == '__main__':
    main()
