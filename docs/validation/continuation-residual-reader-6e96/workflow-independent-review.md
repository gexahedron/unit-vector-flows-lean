# Independent review: residual-reader hosted controller

**Result: PASS for the controller's source/provenance design. No compiler acceptance is asserted.**

Reviewer: witness_geometry. Review date: 2026-12-10. This was a read-only review of the workflow and immutable source inputs. No Lean, Lake, compiler, build, cache restore, or workflow execution was launched by the reviewer.

## Exact objects reviewed

- Candidate controller: residual-reader-reviewed-cache-6e96-candidate.yml, 15,282 bytes, SHA256 `f3a3364103111793a0fa116e537fc399a6feb4a285a7fd91a2d80f93ee93ba2c`.
- Baseline: [.github/workflows/readout-geometry-reviewed-cache-6e96.yml at cd27057](https://github.com/gexahedron/unit-vector-flows-lean/blob/cd27057/.github/workflows/readout-geometry-reviewed-cache-6e96.yml), Git blob `a40d799f669565a9fe8605e18aff69e0a16e4987`, 17,044 bytes, SHA256 `3e00e4e405dcc61aec5bca3c7fd616c4837b45c4ef74ea00d5899ce33551718f`. The public bytes match the supplied local baseline.
- Immutable proof source: [2a7ff96c61da7a23836c93b6dba507154f5fedbf](https://github.com/gexahedron/unit-vector-flows-lean/commit/2a7ff96c61da7a23836c93b6dba507154f5fedbf), tree `6b20c4e9d4996cdd97e02ae95804761b4a09a6db`, sole parent `823065e09d10b0251c770b0f399ce9424fd15f50`. The GitHub commit object independently confirms tree and parent.
- Promotion review: [standalone-residual-promotion/README.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/2a7ff96c61da7a23836c93b6dba507154f5fedbf/docs/research/continuation-readout-retention-6e96/standalone-residual-promotion/README.md), SHA256 `1a9cecdd0a38aaba19cebb240ac7ef8d974ed400e0a0d607325b2c7561d6d12f`.

## Scope of the specialization

I inspected the full candidate and its complete diff against the baseline. The changes are confined to the immutable proof source, branch/concurrency name, contribution path, exact owned-root/audit inventories and hashes, readable-evidence paths, and descriptive labels. Cache checks, producer verification, all seven pinned controllers/configuration files, fresh-build handling, time/memory/worker limits, receipt-copy logic, and checkpoint preservation are unchanged.

The workflow has read-only contents/actions permissions, a unique push branch, no credential persistence after checkout, and no cancellation of an existing run. It asserts both the exact checkout and its accepted RegionalReadoutJets parent, checks the working diff, and cannot supply an alternative module list.

## Exact contribution and source bytes

The contribution is `ci/lean/contributions/continuation-residual-reader-20261210-6e96.json`, SHA256 `5fccbfe3c986ed71fe9193a605f49d2aadb1d137bb953d599ea15a73213e5f91`. It names action `continuation-maps--breaking-sliced-inverse`, two implementation roots and one audit. The official planner includes the audit among the three owned roots.

| Owned module | SHA256 |
| --- | --- |
| JainFirst.Analysis.SpatialChartHamiltonianResidualCorrection | `9bf722dba2a4f24aaa0a551b9a096692b1f29944ae1a29b03b3f7182c980ba66` |
| JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound | `34e4a9478a728c04354b123b8cdf80eebd41cc19627e949a0be40c52c428ae4e` |
| JainFirst.Pairwise.NativeContinuationPreglueResidualReaderAudit | `76ca01da57db2f814cf4115df6df80b5995d517cabcb8e9c368b038ddf05c038` |

I fetched all three sources and the manifest at the immutable proof commit and independently computed these hashes. The only audit module is the third row. The workflow checks the exact sorted roots and singleton audit after restoration and checks the full source-hash dictionary again when collecting new consumer receipts.

The immutable source's seven pinned files also match their controller literals:

| File | SHA256 |
| --- | --- |
| tools/lean/ci.py | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| tools/lean/local_ci.py | `860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28` |
| tools/lean/lean_gate.py | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| lake-manifest.json | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |
| lean-toolchain | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| lakefile.toml | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| .github/workflows/lean-ci.yml | `1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45` |

## Cache progress and fresh proof separation

The retained checkpoint check binds repository, run `48464673709`, attempt 1, original workflow/event/head/branch, completed failed-run status, artifact `16366073462`, its exact name/size/digest, non-expiry and uniqueness. The retained digest is `sha256:0b86883a8a5e7d205bf8f80cc4624e558b1f7311eb4828771e35446e8009b59b`. All restored producer plans must identify `b3c2fb08af0ea3f07de0d14779a44e7555f9b8d2`. That prior failed run supplies cached progress only.

The official planner/build/fetch tools remain unchanged. The fixed nonempty contribution sets fresh mode; the build passes `--fresh`, `--jobs 1` and `--memory-mib 10000`. No continue-on-error was introduced. The existing 270-minute build and 330-minute job limits remain.

I additionally inspected the pinned official fresh-gate implementation. It excludes every owned module's cached outputs from the private fresh namespace, records borrowed dependencies, checks their stability, checks owned-source identity before/after the build, and requires explicit audit roots for fresh mode. The successful status itself still says review is required.

## Receipts and limitations

The collector only selects runs at the new immutable proof source; restored b3 producer runs cannot be selected. It requires exact roots, audit, source hashes and `whole_project = false`, and rejects multiple new consumer runs. Source files, the contribution and configuration pins are copied byte-for-byte with hash checks; available plans, summaries, strict results, inherited-dependency records and all three root logs are preserved as original text. The index distinguishes orchestration commit/workflow identity from proof source identity.

The collector deliberately preserves diagnostics after a failed or incomplete build. Missing receipts or no new consumer run therefore do not by themselves make the collector fail; the index explicitly records that condition and says acceptance is none. This does not weaken the official build gate and does not establish proof acceptance. Actual fresh completion, strict records, dependency stability and the exhaustive audit's rendered contracts/counts must still receive independent review.

No gate, cache-provenance or receipt-integrity weakening was found in this specialization. This report does not certify future run success or accept the three mathematical modules. The action remains open.

