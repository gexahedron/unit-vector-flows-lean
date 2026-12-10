#!/usr/bin/env python3
"""Read-only comparison of actual 82ac107a hosted execution records.

Input files are the raw GitHub run/jobs objects, complete plain job log and a
reviewer-supplied identity binding. This checks the accepted 12c execution
structure with current pins. It never executes publisher, builder or Lean code,
performs network requests, or grants independent acceptance by itself.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
METADATA = ROOT.parent / 'local-fullness-final-82ac107a'
MANIFEST_SHA = '0c078007f701a32892f711f26d3e36867cfa17bdc7c01d7830906946ad26a082'
BASE = '82ac107abaf37ef4eb8740863f12d5bd90cf1bfd'
EVIDENCE = '1ed91b41400cd07a04413e5bd3bd5220a058a57e'
PROOF = '8aae6fe5829cafb925b5882268572ce5dbfa2054'
MANIFEST_PATH = 'docs/validation/continuation-local-fullness-4f58/metadata-publication-manifest-82ac107a.json'
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
BRANCH = 'work/continuation-local-fullness-reconstruction-4f58'
WORKFLOW = '.github/workflows/continuation-local-fullness-reconstruction-4f58.yml'
JOB = 'reconstruct-and-publish-reviewed-text'
STEPS = [
    'Set up job',
    'Load and verify the two exact reviewed public sources',
    'Reconstruct the exact eight reviewed output byte strings',
    'Independently verify all eight files then create only their text blobs',
    'Complete job',
]
WRITE_SCOPE = 'Only POST /repos/gexahedron/unit-vector-flows-lean/git/blobs with encoding=utf-8'
CHECKPOINT_COUNTS = [0, 1, 2, 3, 4, 5, 6, 7, 8, 8]


def require(value, message):
    if not value:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result


def loads(raw):
    return json.loads(raw, object_pairs_hook=unique)


def read(path):
    raw = path.read_bytes()
    return raw, loads(raw)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def identity(raw):
    return {'bytes': len(raw), 'sha256': sha(raw), 'gitBlobSha1':
            hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def encoded(value, sorted_keys=False):
    return (json.dumps(value, ensure_ascii=False, sort_keys=sorted_keys, indent=2) + '\n').encode()


def check_fields(value, expected, context):
    for key, wanted in expected.items():
        require(value.get(key) == wanted, context + ': ' + key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['run', 'jobs', 'log', 'bindings', 'out']:
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    require(not args.out.exists(), 'Use a new output directory')
    run_raw, run = read(args.run)
    jobs_raw, jobs = read(args.jobs)
    bindings_raw, bindings = read(args.bindings)
    log_raw = args.log.read_bytes()
    log = log_raw.decode('utf-8', errors='strict')
    manifest_raw, manifest = read(METADATA / 'metadata-publication-manifest-82ac107a.json')
    review_raw, review = read(METADATA / 'independent-generated-diff-review.json')
    require(sha(manifest_raw) == MANIFEST_SHA, 'Accepted manifest changed')
    require(sha(review_raw) == manifest['generatedDiffReviewSha256'] and
            review['result'] == 'accepted', 'Independent output acceptance changed')
    require(manifest['files'] == review['reviewedFiles'], 'Accepted output identities disagree')
    files = manifest['files']
    require(len(files) == manifest['fileCount'] == 8, 'Expected eight accepted files')
    require(sum(x['bytes'] for x in files) == manifest['totalBytes'] == 15891345,
            'Expected exact accepted byte total')
    require(all(set(x) == {'path', 'bytes', 'sha256', 'gitBlobSha1'} for x in files),
            'Unexpected accepted identity fields')
    controller = bindings['controllerCommit']
    control = bindings['publicControlCommit']
    for value in [controller, control, bindings['controllerTree']]:
        require(re.fullmatch('[0-9a-f]{40}', value) is not None, 'Unfilled commit pin')
    for value in [bindings['reconstructionSha256'], bindings['publisherSha256'],
                  bindings['workflowSha256'], bindings['independentSourceReviewSha256']]:
        require(re.fullmatch('[0-9a-f]{64}', value) is not None, 'Unfilled source pin')

    check_fields(run, {'id': bindings['runId'], 'run_attempt': 1, 'event': 'push',
        'head_sha': controller, 'head_branch': BRANCH, 'path': WORKFLOW,
        'workflow_id': bindings['workflowId'], 'status': 'completed',
        'conclusion': 'success'}, 'Provider run identity')
    require(run['repository']['full_name'] == REPOSITORY, 'Wrong provider repository')
    require(run['html_url'] == 'https://github.com/' + REPOSITORY + '/actions/runs/' +
            str(bindings['runId']), 'Wrong provider run URL')
    require(jobs['total_count'] == len(jobs['jobs']) == 1, 'Expected one job')
    job = jobs['jobs'][0]
    check_fields(job, {'id': bindings['jobId'], 'run_id': bindings['runId'],
        'head_sha': controller, 'name': JOB, 'status': 'completed',
        'conclusion': 'success'}, 'Provider job identity')
    if 'run_attempt' in job:
        require(job['run_attempt'] == 1, 'Unexpected job attempt')
    require([x['name'] for x in job['steps']] == STEPS, 'Unexpected job steps')
    require(all(x['status'] == 'completed' and x['conclusion'] == 'success'
                for x in job['steps']), 'Unsuccessful job step')

    lines = [re.sub(r'^\d{4}-\d{2}-\d{2}T[0-9:.]+Z ', '', x) for x in log.splitlines()]
    verified = [x for x in lines if x.startswith('VERIFIED_PUBLIC_SOURCE ')]
    require(verified == [
        'VERIFIED_PUBLIC_SOURCE reconstruct_reviewed_metadata_4f58.py ' + bindings['reconstructionSha256'],
        'VERIFIED_PUBLIC_SOURCE publish_reconstructed_metadata_4f58.py ' + bindings['publisherSha256']],
        'Logged bootstrap hashes differ from reviewed source')
    source_marker = 'CONTINUATION_RECONSTRUCTION_SOURCE_RECEIPT_V1 '
    publisher_marker = 'CONTINUATION_RECONSTRUCTION_RECEIPT_V1 '
    reconstructions = [loads(x[len(source_marker):]) for x in lines if x.startswith(source_marker)]
    checkpoints = [loads(x[len(publisher_marker):]) for x in lines if x.startswith(publisher_marker)]
    require(len(reconstructions) == 1 and len(checkpoints) == 10, 'Unexpected receipt count')
    require(not any(x.startswith('CONTINUATION_RECONSTRUCTION_RECEIPT_FILE_UNAVAILABLE')
                    for x in lines), 'Publication receipt file unavailable')
    reconstruction = reconstructions[0]
    reconstruction_raw = encoded(reconstruction, sorted_keys=True)
    common = {'publicationBaseCommit': BASE, 'acceptedEvidenceCommit': EVIDENCE,
              'proofSourceCommit': PROOF, 'acceptedBindingsSha256': manifest['acceptedBindingsSha256'],
              'generatedDiffReviewSha256': manifest['generatedDiffReviewSha256'],
              'originalManifestCommit': control, 'originalManifestPath': MANIFEST_PATH,
              'originalManifestSha256': MANIFEST_SHA,
              'acceptedGeneratedTimestamp': manifest['generatedTimestamp'], 'noLeanRun': True}
    check_fields(reconstruction, {**common,
        'schema': 'continuation-local-fullness-exact-metadata-reconstruction/v1',
        'result': 'exact-reviewed-bytes-reconstructed', 'publicationBaseTree': manifest['publicationBaseTree'],
        'publicControlCommit': control, 'generatedComparisonSha256': manifest['generatedComparisonSha256'],
        'candidateSha256': manifest['candidateSha256'], 'updaterSha256': manifest['updaterSha256'],
        'controllerSha256': bindings['reconstructionSha256'], 'baselineBuilderInputs': 5384,
        'ownedSourceFiles': 8, 'protectedInputCount': 5391, 'builderExitCode': 0,
        'builderAndUpdaterUnchanged': True, 'byteReconstructionOnly': True,
        'remoteMutationPerformed': False, 'outputs': files}, 'Reconstruction receipt')
    actual_time = datetime.datetime.fromisoformat(reconstruction['actualTimestampBeforeReplacement'])
    require(actual_time.tzinfo is not None, 'Runtime timestamp lacks timezone')
    provenance = reconstruction['timestampProvenance']
    html = next(x for x in files if x['path'] == 'blueprint/index.html')
    check_fields(provenance, {'confirmedPublicManifestCommit': control,
        'manifestPath': MANIFEST_PATH, 'manifestSha256': MANIFEST_SHA,
        'jsonPointer': '/generatedTimestamp', 'occurrencesReplaced': 1,
        'htmlSha256AfterReplacement': html['sha256']}, 'Timestamp provenance')
    require(re.fullmatch('[0-9a-f]{64}', provenance['htmlSha256BeforeReplacement']) is not None,
            'Invalid pre-restoration HTML identity')
    summaries = []
    for line in lines:
        if line.startswith('{'):
            try:
                value = loads(line)
            except (json.JSONDecodeError, ValueError):
                continue
            if isinstance(value, dict) and value.get('result') == 'exact-reviewed-bytes-reconstructed':
                summaries.append(value)
    require(summaries == [{'result': 'exact-reviewed-bytes-reconstructed', 'outputs': 8,
        'bytes': manifest['totalBytes'], 'receiptSha256': sha(reconstruction_raw)}],
        'Actual reconstruction summary is unbound')

    require([len(x['uploaded']) for x in checkpoints] == CHECKPOINT_COUNTS,
            'Unexpected publication progress sequence')
    for index, checkpoint in enumerate(checkpoints):
        require(not ({'error', 'errorType', 'stoppedPhase'} & set(checkpoint)), 'Publication error')
        count = CHECKPOINT_COUNTS[index]
        expected_uploads = [{**spec, 'returnedGitBlobSha1': spec['gitBlobSha1'],
                             'encoding': 'utf-8'} for spec in files[:count]]
        status = ('eight-original-reviewed-text-outputs-verified' if index == 0 else
                  'eight-original-reviewed-text-blobs-verified' if index == 9 else
                  'confirmed-' + str(count) + '-of-eight-text-blobs')
        check_fields(checkpoint, {**common,
            'schema': 'continuation-local-fullness-reconstructed-eight-text-publication/v1',
            'mode': 'publish', 'proofRunId': 48451753075,
            'publisherSourceSha256': bindings['publisherSha256'],
            'reconstructionSourceSha256': bindings['reconstructionSha256'],
            'controllerCommit': controller, 'reconstructionReceiptSha256': sha(reconstruction_raw),
            'allEightOriginalByteIdentitiesVerifiedBeforeAnyPost': True,
            'permittedWrite': WRITE_SCOPE, 'selected': files, 'uploaded': expected_uploads,
            'status': status}, 'Publication checkpoint ' + str(index))
    publication_raw = encoded(checkpoints[-1])
    result = {'schema': 'continuation-local-fullness-actual-execution-comparison/v1',
        'result': 'ready-for-independent-execution-review',
        'publicationBaseCommit': BASE, 'acceptedEvidenceCommit': EVIDENCE,
        'publicControlCommit': control, 'controllerCommit': controller,
        'runId': bindings['runId'], 'jobId': bindings['jobId'],
        'inputBindings': identity(bindings_raw), 'providerRun': identity(run_raw),
        'providerJobs': identity(jobs_raw), 'completeJobLog': identity(log_raw),
        'sourceReconstructionReceipt': identity(reconstruction_raw),
        'finalPublicationReceipt': identity(publication_raw),
        'publicationCheckpointUploadedCounts': CHECKPOINT_COUNTS,
        'confirmedOutputs': files, 'confirmedOutputCount': 8,
        'confirmedTotalBytes': manifest['totalBytes'],
        'baselineBuilderInputs': 5384, 'ownedSourceFiles': 8, 'protectedInputCount': 5391,
        'reviewerBuilderOrLeanRuns': 0, 'reviewerRemoteMutations': 0,
        'comparisonHelperSha256': sha(Path(__file__).read_bytes())}
    args.out.mkdir(parents=True)
    (args.out / 'reconstruction-receipt.json').write_bytes(reconstruction_raw)
    (args.out / 'publication-receipt.json').write_bytes(publication_raw)
    (args.out / 'comparison-result.json').write_bytes(encoded(result))
    print(json.dumps({'result': result['result'], 'out': str(args.out.resolve()),
        'comparison': identity(encoded(result)), 'sourceReceipt': identity(reconstruction_raw),
        'publicationReceipt': identity(publication_raw)}, indent=2))


if __name__ == '__main__':
    main()
