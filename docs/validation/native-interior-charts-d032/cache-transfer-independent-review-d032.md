# Independent review of the bounded old-cohort cache transfer

## Narrow verdict

**Ready to run the authorized dependency-candidate transfer.** The final
extractor, compressed control, and workflow preserve the authenticated old
cohort and explicitly stop short of cache-use qualification or mathematical
acceptance. This is a source/control review before execution of the new hosted
workflow; it does not claim that the thirty-seven artifacts have already been
produced or downloaded.

Reviewer: independent `math_scout` agent, which authored none of the extractor,
control, workflow, original receipt probe, or mathematical implementations.
Review date: 2026-12-09. No shared cache installation, source compilation,
blueprint mutation, or GitHub mutation was performed by this review.

## Reviewed identities and scope

The current working files and staged Git blobs both match these identities:

| File | SHA-256 |
| --- | --- |
| `tools/lean/native_interior_cache_extract_d032.py` | `6e2a6654c02abb97142f7197124aa7e67c6664bc16a97be0f57ab5078db48a69` |
| `.github/workflows/native-interior-cache-extract-d032.yml` | `59479774a50fb6349c7925bdc18ad68f9e094931048615485c3613a1dab6d6bb` |
| `ci/lean/native-interior-cache-extract-d032.json` | `791d33adf4a1d437482cd02865d32164482399f227d0f0b8dfa94f3fae80962e` |
| `ci/lean/native-interior-cache-extract-d032.control.json.gz` | `c08730a6d9dcda6916b7b41e1bcca5da2194d318b36ff55bb00293878ccceb53` |

The 386-byte envelope binds the 2,351,030-byte gzip and its 13,823,299-byte
decoded JSON, whose SHA-256 is
`ad36006b2db56a8830361caa73409edf9c4abdf8c60cbb922c4b1f4f233ba22b`.
Removing only the final `expected_parts: 37` field reproduces the earlier
independently reviewed control's canonical encoded bytes, SHA-256
`fed4696096c4662315d9211029875106e3586065b30d1455c06b4f9cb1782143`.
Thus compression and the authorized part-count change did not change the
reviewed sources, selected members, historical tuples, or donor plan.

The 455 seed modules expand to a coherent cohort of 2,732 project modules.
All 2,732 actual current source hashes and all three root configuration hashes
match the control. None of the nineteen currently owned implementation/audit
roots occurs in the transferred cohort. Its 16,392 old output companions
partition exactly and disjointly into 11,632 selected artifact files and 4,760
retained local-donor records, with identical old size/hash bindings. The donor
records account for 145,407,980 bytes; this comparison checks their planned
identities, not their current physical bytes.

The selected transfer contains 17,355 files: 11,632 output companions, 2,732
receipts, 2,732 logs, 258 retry-history records, and one producer marker. Their
exact total is 2,289,626,044 uncompressed bytes, excluding added transfer
metadata and manifests.

## Independent provenance and receipt checks

I rehashed the original 38,694,950-byte inventory and archive envelope against
the extractor's fixed identities, then independently compared every selected
member and every cohort output/input binding. The producer pins identify
artifact `16066917724`, export run `47831765399`, attempt 1, producer head
`ef7f7cd697601be0dc69541ea4a6e9b239d5f9e6`, workflow commit
`db45eef9e4b543beb605d7b8b5eefef52127bf04`, and proof source
`653507215f907fd3bca795e79e83d4c6719d45c5`.

Separately, I streamed the entire original durable receipt/log archive:
199,021,697 decoded bytes and 9,032 JSONL records, SHA-256
`a931fada3e12916f3a99f38532c75d79c62c9b94203919f8e4e814698d6f8096`.
I decoded and rehashed all 5,722 selected receipt/log/history file bodies. For
every one of the 2,732 receipts I checked its successful stable result, compiler
identity, equal complete before/after input maps, original-input digest, exact
six-output map, current source identity, actual log binding, and retry-history
bindings. All 11,363 recorded project-dependency relationships have complete,
compatible six-companion imported tuples inside the cohort.

These are historical successes. Their recorded runs are `47597719407`,
`47634734963`, `47643328669`, `47689991654`, and `47704159865`. They are not
fresh checks performed by the later export run. In particular, 2,714 receipts
have no `sourceReplay.kind` field, and eighteen record `fresh-compiler`; the
extractor does not mislabel the whole cohort as a fresh export-run build.

The new hosted execution must still authenticate the complete fixed ZIP and
inner tar bytes before extraction, recheck both copies of the inventory, and
revalidate the selected historical receipts after extraction. Those are runtime
gates, not actions claimed to have occurred in this pre-execution review.

## Bounds, paths, and workflow

The compressed-control loader bounds envelope and compressed input sizes,
rejects symlinks, reads at most the declared decoded length plus one byte, and
checks both compressed and decoded hashes. I tested rejection of a forbidden
payload path, corrupted compressed binding, incorrect decoded length, and a
symlink envelope. The valid final envelope passes and produces the exact
independently reviewed raw control.

The tar reader rejects traversal, absolute/noncanonical paths, links, duplicate
or unlisted members, wrong sizes, premature or missing final inventory, and
members after that inventory. It checks every selected file's actual byte count
and hash and bounds the complete old uncompressed archive. Independent small
synthetic stream probes exercised those rejection paths and selected-content
hash failure. Allocation probes also confirmed rejection of oversized metadata,
oversized individual module groups, and excessive part counts.

I reproduced the final thirty-seven-part allocation. The base metadata payload
in part 01 is 54,914,993 bytes; the largest planned payload before its final
manifest is 66,058,474 bytes. The runtime checks each part's actual file-byte
total, including its manifest, against 67,108,864 bytes (64 MiB), and demands
exactly the reviewed thirty-seven parts. The hard ceiling is forty parts.
These bounds concern uncompressed file bytes; GitHub's uploaded ZIP byte lengths
are separate transport measurements and are not asserted by this review.

The workflow is push-only on `codex/paper-frontier-20261209-d032`, restricted to
the four reviewed files, with exact repository/ref guards, read-only contents
and actions permissions, no persisted checkout credentials, and no cancellation
of another running transfer. I checked all forty upload steps individually:
each is guarded by successful extraction and its own manifest's presence, has
the matching part-specific name/path, includes hidden files, uses compression
level 6, and fails if its files are missing. The hidden-file inclusion preserves
the `.lake` output paths. The current plan produces parts 01–37; the remaining
three guarded upload steps should not run.

## Required downstream work

The receiver must independently bind the actual bytes of all retained local
donors and all external/builtin inputs before reusing this cohort. In particular,
this review does not discharge the twenty-four companion checks for the four
separately identified external modules: Mathlib's
`Topology.Algebra.InfiniteSum.ContinuousEval` and TauCeti's
`Analysis.Calculus.SmoothSeries`,
`Geometry.Manifold.ContMDiffMap.Chart.SecondCountable`, and
`Geometry.Manifold.ContMDiffMap.Chart.SmoothEvaluation`.

After those gates, the action still requires fresh successful checks of its
owned implementation/audit roots and independent original-contract/evidence
acceptance. Every transfer manifest retains the
`dependency-candidate-transport-only` label. Neither this review nor the
workflow changes the theorem's mathematical hypotheses, its seven prerequisite
edges, or its blueprint status.
