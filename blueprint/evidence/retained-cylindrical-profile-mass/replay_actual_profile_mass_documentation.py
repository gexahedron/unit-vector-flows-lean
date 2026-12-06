#!/usr/bin/env python3
"""One read-only verification of the already-applied documentation update.

Calls only the frozen helper's accepted_state() and plan(); never calls its
application or preview entry points. Writes staging/evidence only outside the
repository. This records a later nonmutating replay, not recovered apply stdout.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
BUILD = Path('/tmp/jain-606cb51aed47-build').resolve()
REPO = Path('/tmp/jain-606cb51aed47').resolve()
HELPER = BUILD / 'update_profile_mass_documentation.py'
ACCEPTANCE = BUILD / 'hosted/profile-mass-hosted-acceptance-47664619803.json'
BASE_COMMIT = 'c267ca61d2fef7dc86d6ed5c78e1caaa07dd7df9'
EXPECTED_HELPER = 'f72adfb2cd28da605b3bee8a92fc279fb38c3f7f6bf973371fb48d5c7ff68b09'
EXPECTED_ACCEPTANCE = 'dcf2ffd0b2a9ece6955461300c0b2ed1b6471a8a32d8e5970ee144b28847a43f'
EXPECTED_COUNTS = {'actions': 608, 'arrows': 1408, 'proved': 510, 'open': 96, 'conditional': 2}
DOCS = ('README.md', 'blueprint/README.md', 'leftover_plan.md', 'blueprint/coordination.md')
RECEIPT = BUILD / 'profile-mass-documentation-actual-nonmutating-replay.json'
MARKDOWN = BUILD / 'profile-mass-documentation-actual-nonmutating-replay.md'
COUNT_PATTERNS = {
    'README.md': r'The displayed blueprint contains \*\*\d+ atomic actions and \d+ arrows\*\*, the full prerequisite closure of target: \*\*\d+ Formalized, \d+ Open and \d+ Conditional\*\*\.',
    'blueprint/README.md': r'The current graph contains \d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\.',
    'leftover_plan.md': r'The \[current blueprint\]\(blueprint/index\.html\) has \*\*\d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\*\*\.',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git(*args):
    env = os.environ.copy()
    env['GIT_OPTIONAL_LOCKS'] = '0'
    return subprocess.check_output(['git', '-C', str(REPO), *args], env=env)


def span_for_digest(text, path, digest):
    # The six paragraph/heading edits occupy whole source lines. The three
    # count edits occupy exact count sentences, which may be within a line.
    candidates = {(m.start(), m.end()) for m in re.finditer(r'^.*$', text, re.MULTILINE)}
    if path in COUNT_PATTERNS:
        candidates.update((m.start(), m.end()) for m in re.finditer(COUNT_PATTERNS[path], text))
    matches = [(a, b) for a, b in candidates if sha(text[a:b].encode('utf-8')) == digest]
    require(len(matches) == 1, 'Expected one exact recorded span digest in ' + path)
    return matches[0]


def main():
    require(not RECEIPT.exists() and not MARKDOWN.exists(), 'Refuse to replace an earlier replay receipt')
    require(sha(HELPER.read_bytes()) == EXPECTED_HELPER, 'Frozen documentation helper changed')
    acceptance_raw = ACCEPTANCE.read_bytes()
    require(sha(acceptance_raw) == EXPECTED_ACCEPTANCE, 'Actual independent acceptance changed')
    require(git('rev-parse', 'HEAD').decode().strip() == BASE_COMMIT, 'Unexpected current preintegration Git HEAD')
    require(git('cat-file', '-t', BASE_COMMIT).decode().strip() == 'commit', 'Base object is not a commit')
    base_tree = git('rev-parse', BASE_COMMIT + '^{tree}').decode().strip()
    live_before = {name: (REPO / name).read_bytes() for name in DOCS}

    spec = importlib.util.spec_from_file_location('frozen_profile_mass_documentation_replay', HELPER)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    require(helper.DOCS == DOCS, 'Frozen four-document scope changed')
    # The real integrated acceptance and live blueprint are read and checked.
    # No projected counts, synthetic acceptance, or preview state is used.
    _, counts, accepted = helper.accepted_state(REPO, ACCEPTANCE)
    require(counts == EXPECTED_COUNTS, 'Actual integrated counts differ from the requested state')
    require(accepted['status'] == 'PASS', 'Independent acceptance is not PASS')

    stage = Path(tempfile.mkdtemp(prefix='documentation-actual-nonmutating-replay-', dir=BUILD)).resolve()
    require(not stage.is_relative_to(REPO), 'Replay staging must be outside the repository')
    original_repo = stage / 'original-docs'
    original_repo.mkdir()
    originals_from_git = {}
    git_blobs = {}
    for name in DOCS:
        raw = git('show', BASE_COMMIT + ':' + name)
        originals_from_git[name] = raw
        git_blobs[name] = git('rev-parse', BASE_COMMIT + ':' + name).decode().strip()
        p = original_repo / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)

    # Exactly one call of the reviewed deterministic edit planner.
    originals, outputs, records = helper.plan(original_repo, counts, accepted)
    require(originals == originals_from_git, 'Planner did not consume the exact committed originals')
    require(len(records) == 9, 'Expected exactly nine reviewed changed spans')
    require(len({(r['path'], r['anchor']) for r in records}) == 9, 'Repeated documentation span')
    require(set(outputs) == set(DOCS), 'Generated file scope differs from the four docs')

    detailed_records = []
    files = {}
    for name in DOCS:
        require(outputs[name] == live_before[name], 'Replay output differs from current repository document: ' + name)
        old = originals[name].decode('utf-8')
        new = outputs[name].decode('utf-8')
        owned = []
        for record in (r for r in records if r['path'] == name):
            before_start, before_end = span_for_digest(old, name, record['beforeSha256'])
            after_start, after_end = span_for_digest(new, name, record['afterSha256'])
            require(old[before_start:before_end] != new[after_start:after_end], 'Recorded span made no actual change')
            owned.append((before_start, before_end, after_start, after_end, record))
        owned.sort()
        require(all(a[1] <= b[0] and a[3] <= b[2] for a, b in zip(owned, owned[1:])), 'Overlapping or reordered spans')
        old_cursor = new_cursor = 0
        regions = []
        for before_start, before_end, after_start, after_end, record in owned:
            before_region = old[old_cursor:before_start].encode('utf-8')
            after_region = new[new_cursor:after_start].encode('utf-8')
            require(before_region == after_region, 'Text outside a reviewed span changed: ' + name)
            regions.append({'bytes': len(before_region), 'sha256': sha(before_region)})
            detailed_records.append({**record,
                'beforeStartByte': len(old[:before_start].encode('utf-8')),
                'beforeEndByte': len(old[:before_end].encode('utf-8')),
                'afterStartByte': len(new[:after_start].encode('utf-8')),
                'afterEndByte': len(new[:after_end].encode('utf-8'))})
            old_cursor, new_cursor = before_end, after_end
        before_tail = old[old_cursor:].encode('utf-8')
        after_tail = new[new_cursor:].encode('utf-8')
        require(before_tail == after_tail, 'Trailing text outside reviewed spans changed: ' + name)
        regions.append({'bytes': len(before_tail), 'sha256': sha(before_tail)})
        files[name] = {'beforeSha256': sha(originals[name]), 'afterSha256': sha(outputs[name]),
            'currentRepositorySha256': sha(live_before[name]), 'generatedEqualsCurrentRepository': True,
            'gitOriginalBlob': git_blobs[name], 'changedSpanCount': len(owned),
            'outsideSpanRegionsPreserved': regions}
        p = stage / 'replayed-docs' / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(outputs[name])

    require(len(detailed_records) == 9, 'Detailed span inventory differs')
    require({name: (REPO / name).read_bytes() for name in DOCS} == live_before,
            'Current documentation changed during this read-only replay')
    require(sha(HELPER.read_bytes()) == EXPECTED_HELPER and ACCEPTANCE.read_bytes() == acceptance_raw,
            'Helper or acceptance changed during replay')
    require(helper.counts_of(helper.read_json(REPO / 'blueprint/milestones.json')) == counts,
            'Live counts changed during replay')

    receipt = {
        'schema': 'jain-first.profile-mass-documentation-nonmutating-actual-replay.v1',
        'status': 'NONMUTATING_ACTUAL_DOCUMENTATION_REPLAY_PASS',
        'verificationScope': 'One replay of the frozen plan() against committed preintegration documentation, using the actual independently accepted integration and live counts; four current docs compared byte-for-byte.',
        'originalApplyStdoutRecovered': False,
        'receiptMeaning': 'This records the later read-only replay; it is not the original application invocation receipt.',
        'repository': str(REPO), 'originalGitCommit': BASE_COMMIT, 'originalGitTree': base_tree,
        'stagingDirectory': str(stage), 'helperPath': str(HELPER), 'helperSha256': EXPECTED_HELPER,
        'acceptancePath': str(ACCEPTANCE), 'acceptedSha256': EXPECTED_ACCEPTANCE,
        'acceptanceStatus': accepted['status'], 'runId': accepted['runId'], 'artifactId': accepted['artifactId'],
        'counts': counts, 'files': files, 'changedSpans': detailed_records,
        'exactChangedSpanCount': 9, 'exactGeneratedFileCount': 4, 'planInvocationCount': 1,
        'otherClaimsAndHistoricalParagraphsPreserved': True,
        'outsideEveryReviewedSpanByteIdentical': True,
        'repositoryWritten': False, 'documentationApplyInvoked': False,
        'proofOrMathematicalStatusWritten': False, 'acceptanceCreated': False,
        'verifierPath': str(Path(__file__).resolve()), 'verifierSha256': sha(Path(__file__).read_bytes()),
    }
    RECEIPT.write_text(json.dumps(receipt, indent=2) + '\n')
    lines = [
        '# Actual documentation application: nonmutating replay verification\n\n',
        '**PASS — all four generated documents are byte-identical to the current repository documents; exactly nine reviewed spans changed.**\n\n',
        'This is a later read-only verification of the already-applied update. It does **not** claim to recover the original `--apply` stdout or to perform another application. The verifier called the frozen helper’s `plan()` exactly once on originals extracted from the committed Git tree, using the actual independent PASS and actual integrated blueprint counts. It invoked neither application nor preview mode and wrote only to private staging/evidence outside the repository.\n\n',
        '## Exact inputs\n\n',
        f'- Original Git commit: `{BASE_COMMIT}`.\n',
        f'- Original Git tree: `{base_tree}`.\n',
        f'- Frozen documentation helper SHA256: `{EXPECTED_HELPER}`.\n',
        f'- Actual independent acceptance SHA256: `{EXPECTED_ACCEPTANCE}`.\n',
        f'- Hosted run: `{accepted["runId"]}`; artifact: `{accepted["artifactId"]}`.\n',
        '- Actual integrated counts: **608 actions, 1,408 arrows; 510 Formalized, 96 Open, 2 Conditional**.\n',
        f'- Private replay staging: `{stage}`.\n\n',
        '## Four exact file comparisons\n\n',
        '| Document | Original committed SHA256 | Generated and current SHA256 | Changed spans |\n',
        '|---|---|---|---:|\n',
    ]
    for name, item in files.items():
        lines.append(f'| `{name}` | `{item["beforeSha256"]}` | `{item["afterSha256"]}` | {item["changedSpanCount"]} |\n')
    lines += ['\n## Nine exact reviewed spans\n\n',
              '| Document / anchor | Before SHA256 | After SHA256 |\n',
              '|---|---|---|\n']
    for item in detailed_records:
        lines.append(f'| `{item["path"]}` — {item["anchor"]} | `{item["beforeSha256"]}` | `{item["afterSha256"]}` |\n')
    lines += [
        '\n## Preservation and scope\n\n',
        'The verifier independently located each recorded before/after span by its exact digest, required nine distinct nonempty edits in the same order, and compared every intervening and trailing byte region. Every region outside those nine spans is identical. This preserves other contributors’ claims and historical paragraphs outside the reviewed edits. The JSON receipt records byte offsets and hashes of every preserved region.\n\n',
        'The actual helper’s `accepted_state()` checked the integrated independent PASS, accepted proof/configuration inventories, six strict checks, integration evidence, manuscript source/PDF, required action statuses, finite-chord prerequisite, and agreement of the live counts with the source audit and frozen lock. The counts and all four current documents were checked again at the end. No proof file, mathematical status, coordination paragraph outside the reviewed span, or repository file was written by this replay.\n\n',
        'This receipt addresses only the concrete documentation-application gate. It adds no new proof tests or mathematical acceptance claim.\n',
    ]
    MARKDOWN.write_text(''.join(lines))
    print(json.dumps({'status': receipt['status'], 'counts': counts, 'files': files,
                      'changedSpanCount': len(detailed_records), 'receipt': str(RECEIPT),
                      'receiptSha256': sha(RECEIPT.read_bytes()), 'markdown': str(MARKDOWN),
                      'markdownSha256': sha(MARKDOWN.read_bytes())}, indent=2))


if __name__ == '__main__':
    main()
