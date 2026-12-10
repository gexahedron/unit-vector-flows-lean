# Independent donor workflow review for fourth validation

Decision: PASS for the narrow donor refresh. This is a static workflow and provider-metadata review, not a Lean validation result.

## Candidate and exact delta

Baseline workflow Git blob: e85e3fe7eceae7b5ba2bb0d2465fb1986126de0b.
Candidate workflow Git blob: 376b099d444a2f1beb703ad346ab1785713a246c.
Candidate length: 9679 UTF-8 bytes.
Candidate SHA-256: 0dd21ccd4aefeb0e75e15a04864e67eecfffe830e1b4f0c282b75013f579467b.

I independently fetched both blobs and checked that the candidate equals the baseline after exactly these replacements, with no other byte changes:

- 48459027523 -> 48466934332: four occurrences, comprising three owned cache prefixes and one provenance comment.
- 33b9368eb6b3f1cc8ac778eb505d2833f55a8ed9 -> b195c5433b12b057ee4b87d827afe6875f69314c: one provenance-comment occurrence.
- 16362188600 -> 16364624066: one artifact identifier.
- 3633377173 -> 3659887345: one exact outer ZIP byte count.
- 2c1dfb147524c5a905bb65510fa149a342447777fb1a58861807624cded96195 -> 36fee0b8886188982ca92a95faffb4b0da022b947a90f8c7754c2129117496c7: one outer ZIP SHA-256.

Thus contribution selection, producer identity printing, planner, build/fresh gate, resource limits, permissions, archive checks, checksum checks, common restore, and cache ownership are byte-identical to the previously reviewed workflow. Prior baseline review: 0e2223f33611b25f9a47f45b8f54719f1debe74b.

## Independent provider binding

The complete final GitHub run/jobs/artifacts objects were independently fetched and preserved, with canonical serialization and verbatim response bytes bound by manifest Git blob 926317c17144e4dffc8afb49e19e6d96481357cd. Selected artifact canonical object: c8a79ebae7f2ec784e57e0516a0ae24ce569555a.

Provider facts:
- Run 48466934332, attempt 1, completed with failure.
- Job 148881222675, completed with failure at 2026-12-10T04:20:40Z.
- Head 78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356.
- Artifact 16364624066, name lean-checkpoint-1.
- Size 3659887345 bytes.
- Digest sha256:36fee0b8886188982ca92a95faffb4b0da022b947a90f8c7754c2129117496c7.
- Created/updated 2026-12-10T04:20:38Z; expires 2026-12-24T04:20:13Z; expired false at retrieval.
- Artifact workflow_run.id and head_sha match this run and head.

I separately fetched integration commit b195c5433b12b057ee4b87d827afe6875f69314c, tree efaef8a99c9a47ff27894cef0909f297b9940754, with parents d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231 and 78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356.

## Runtime provenance and limits

I read plan-as-printed.json and observations.json at primary evidence commit d9ae2adda388a418cef1f3b2226c5a1f0144a20e under docs/validation/continuation-native-continuity-440d/hosted-failure-48466934332/. The published runtime identity records GITHUB_SHA and GITHUB_WORKFLOW_SHA as b195c5433b12b057ee4b87d827afe6875f69314c, refs/pull/197/merge, run/attempt 48466934332/1, frozen base d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231, and the explicit owned contribution. The printed plan has 110 roots, action continuation-maps--breaking-native-continuity, and the owned ContinuationNativeContinuity.Audit.

The published observations record FRESH true but fresh_checks_started false because the incremental build failed. The donor comment correctly describes failed-run progress; no fresh pass, audit success, or proof acceptance is inferred from this artifact. I did not download the archive, rerun Lean, or fetch the job log. The next run must validate its own resulting source and fresh gate.
