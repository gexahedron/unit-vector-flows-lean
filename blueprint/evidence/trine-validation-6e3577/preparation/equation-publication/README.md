# Equation publication preparation — acceptance pending

This directory prepares the exact immutable source snapshot and shared evidence files for `ordinary-low-dimensional-compactification--trine-equation-passage`. It is **not an acceptance decision**. The original overall run was still `in_progress` in the authenticated context copied here. The full independent checker and accepted-promotion path have not run.

## Paths ready for later review

| Purpose | Absolute path |
| --- | --- |
| Exact source snapshot | `/tmp/trine-equation-publication-6e3577/source-snapshot` |
| Single shared evidence root | `/tmp/trine-equation-publication-6e3577/evidence` |
| Pending acceptance envelope | `/tmp/trine-equation-publication-6e3577/pending/acceptance.json` |
| Exact original artifact copy | `/tmp/trine-equation-publication-6e3577/original-artifact/equation-evidence.zip` |
| Frozen checker copy | `/tmp/trine-equation-publication-6e3577/preparation/review_trine_evidence.py` |
| Prepared baseline, subject to a later current-main review | `/tmp/trine_blueprint_ed7334d_6e3577` |

All acceptance/review/log/support reference objects use paths relative to the single `evidence` directory, including references inside nested review files. Nothing resolves relative to a report's own subdirectory. The preparation records outside `evidence` use explicitly labeled local paths.

## Exact source scope

The mathematical package and actual compiler checkout are both `e0c3591d69ed3b004d06b60526d035153b4f7655`. Seven files were fetched through authenticated GitHub reads at that exact commit: the four owned Lean files, unchanged `CONTRACT.md`, the one-action contribution manifest, and the pinned source review. Every fetched byte string was checked against its returned Git blob; the six registered files also match the frozen SHA256 registry, and the source review matches its pinned Git blob `f2ce3d52f12d9d85dc4a2cc8e8d98b9bd5e37f18`. Each of the four Lean files also equals the corresponding source member in the original proof ZIP.

The source snapshot includes only those seven intended publication files. It contains no old session wrapper or workflow. Exact source sizes and hashes are recorded in `preparation/source-snapshot-manifest.json`.

## Raw evidence, preserved verbatim

The original 7,014,421-byte ZIP remains SHA256 `60777d0dc86b43152459c857f9cd73e7b52215af8244e666cea69ea6efb62708`. Selected members were copied as raw bytes, including the actual compiler receipt, audit transcript, all four root logs, producer/checkpoint/control identities, source and output inventory metadata, dependency companion receipts, plans, and fresh/incremental logs. The full source/compiled inventory shards and output parts remain in the original ZIP; they have not been replaced by inferred summaries.

| Evidence relative to the shared root | SHA256 |
| --- | --- |
| `compiler/run-strict-results.json` | `ce602355cc1f1d30bd99ba57cc73bdc44ed7d341f04b69a21223f98ea567cad0` |
| `audit/JainFirst.Unconditional.NativeTrineEquationPassage.Audit.log` | `ad8cee539b9fe15daafce3590926e1ba20221773a6b0e6eb3e833a7d03f4cc1d` |
| `github/job.log` | `c8ae4c92bde071ec81d976255a19f22d6f29a927aabb3bf5db48e63df88d697e` |
| `artifact/executed-workflow.log` | `b299372b18c7348c60474a12a32e768a44e9e2e5d4f67001021fba3de9ec37b9` |
| `archive/anchored-publication.json` | `bff3cc373857ca4fd6945155d21138e28ab27406a14425a3686f3a3417b27fa1` |
| `historical/source-review.md` | `32e15d7ed36a5433c7c5734c0e4177e2a7c978c070a7a8956633b31ab5822b98` |
| `historical/paper-correspondence.md` | `bd35f9f7768a1e13750cbdd6a89299ca8d599f6f0983b9ac9b46ea0c5b1be7b7` |

The executed workflow was renamed from `.yml` to `.log` only for the existing evidence attachment suffix rule; its bytes are identical to the original ZIP member and authenticated standalone workflow file. The compiler receipt is the original `run-strict-results.json` bytes. No normalizer, inferred field, or rewritten receipt was used.

The producer run is `47903016041`, attempt 1; the successful equation job is `146920592195`; its artifact is `16107101846`. The actual workflow control/event commit is `2b05b47aa1bdba141a65269c28fa575bdfe552f7`. Keep the actual source checkout, workflow/event commit, and run API head identity distinct.

## Durable archive and historical reviews

The exact ZIP is anchored in commit `f51c49f76e80ec4f41c7abeff8d8896bc24b19a0` on the validation-records branch. Its canonical manifest is:

`blueprint/evidence/trine-validation-6e3577/archives/equation/evidence.zip.parts/manifest.json`

Manifest SHA256 is `a7d7d380ebfac7d82b0a150fdaeea04192098251fe149dbc8bb60e0ef2b2cc2d`. It records 27 ordered raw parts under the existing `gexahedron.concatenated-file-parts/v1` schema. The pending artifact review already has a `durableArchive` locator, and hash-bound support references preserve the anchoring receipt and manifest. Reconstruction must use the canonical repository manifest and adjacent parts; the copied support manifest alone is not a new local multipart archive.

The source review and paper correspondence are immutable historical snapshots. Their candidate-stage and compilation-pending language remains untouched. The archive's original pending provenance also remains historical evidence. Following genuine acceptance, add a **new dated support README/report** identifying those exact documents, the completed run, artifact and archive identity, actual reviewed current main, and required publication CI. Reference that new report through `supportingReports`; do not silently update the frozen CONTRACT or historical review hashes. The final evidence summary should point to the new acceptance record.

## Pending gates and prepared source maps

The envelope and all three independent review records remain `PENDING`; reviewers are unset, all 12 acceptance checks are false, audit acceptance counts are unset, and no publication evidence summary is supplied. Raw artifact files retain their actually recorded compiler facts unchanged. Prepared producer metadata and references do not constitute artifact acceptance.

The compatibility draft binds the immutable ed733 preparation baseline only. Main has since advanced. Re-authenticate current main, preserve peer work, and issue a compatibility review for the actual publication baseline before acceptance. No additional baseline was built for this preparation.

`evidence/compatibility/static-equation-closure.json` is the previously reviewed exact-pin recursive project import trace: 1,323 project modules including four owned roots and 1,319 inherited project modules. `preparation/equation-recursive-project-sources.json` is a pure path/SHA256 projection suitable for the frozen checker's optional `--upstream-sources` argument. External packages remain separately bound by fixed configuration and dependency receipts. The original 2,313-entry blueprint-citation map is copied unchanged to `preparation/publication-required-sources.json`; it is not relabeled as a recursive import closure. Actual compiler import receipts describe direct imports, separately from the static recursive trace.

After a genuinely authenticated completed-run context is available, retain the pending snapshot and add the completed context as a new file. The frozen checker copy has SHA256 `bb2579da7b18a9607591b157ee6dbe03d0dc497a012c8899df792f3ca2b38a44`. A later invocation can use the exact original ZIP, profile `equation-passage`, the new completed context, and the reviewed recursive project source map, writing a new full checker report under `evidence/reviews/`. That command has not been executed here. Independent original-contract, artifact, and current-main compatibility acceptance remain separate obligations after the checker passes.

Frozen templates, publication mechanics, original artifacts and reviews remain unchanged. All copies use independent file bytes. No ACCEPTED record, source/status modification, GitHub write, or baseline build was made during this preparation.
