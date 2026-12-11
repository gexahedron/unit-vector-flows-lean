# Independent review of the restarted qualification and fresh driver

Reviewer: `paper_gap_review`. Action: `continuation-maps--breaking-limit-uniqueness`.

## Decision

**Source-level GO for the final fresh driver at SHA-256 `6d99d25c4d6ecb7069f764861cc1cb1e8b93165b0cf01259312e1fa6c3a3398c`.** The earlier diagnostic and one-root progress records remain provisional. The reviewed final procedure can support final evidence if its actual run succeeds and the resulting source, receipts, output, exhaustive audit, and mathematical contracts receive the remaining independent checks.

This document reviews methodology and checks the existing qualification records for consistency. I launched no Lean compiler and did not claim a new independent full rehash of all 67,318 qualified inputs. The final driver's complete before/after authentication is still an execution requirement. The exact reviewed script and metadata hashes are recorded in `methodology-review.json`.

## Qualification inventory

The saved qualification contains 7,029 reachable non-runtime source modules. It admits 7,013 source-compatible dependencies, including 166 project modules, and authenticates all six recorded facets for each admitted module. Its input table contains 67,318 paths. Runtime qualification covers 18,209 members from the official release; 52 explicitly listed non-runtime distribution members are omitted. None of the eight owned implementation/audit roots is inherited.

The 16 missing modules are exactly the eight owned roots and eight unchanged prerequisites: `ContinuationCentralSmallEnergy.ExactCollars`; and `ContinuationCentralEquationPassage.LocalGradient`, `LowerEnergy`, `SeparatedWindowEnergy`, `OrderedCentres`, `TotalLevelEnergy`, `Equation`, and `DensityReadback`.

I independently checked that the summary hashes its actual qualification file; the owned inventory is exact; admitted and missing sets are disjoint and cover the complete recorded source graph; every admitted module has exactly the six facets; every recorded source/facet hash appears consistently in the expected-input table; and every admitted project module's direct project imports are themselves admitted. These are record-consistency checks, distinct from repeating the producer's complete file hashing.

## Original provenance checks completed

The project's retained provider metadata was checked against a newly downloaded original GitHub artifact, not merely against a local self-consistent receipt. Artifact `16252209941` from run `48236704589` has 8,072,617 bytes and SHA-256 `ec7d3227d403e92d77848bc8be1bc8fe63d4663a564ba1c9ccd7362de65529e1`, matching live GitHub metadata. Its controller is `3ff45b9f05951aacf3dc135c699414582e655c1d`, and the packet identifies proof source `0ac9ed514b9c7d2f98629ae96fb9babfed430372`.

I checked the inner compressed payload against its original checksum, verified all 62 tar members against the original manifest, and checked that every retained provider member equals the corresponding live-artifact bytes. This includes the pinned source graph, provenance, native hydration result, and strict inherited-input inventory used by the new qualifier. The exact result is `provider39a2-byte-review.json`. The provider's unrelated owned proof failures are not converted into proof acceptance; its authenticated successful dependency progress is the reusable part.

The external-package inventory also has an independent immutable repository anchor. At commit `59e0bf14c8c872203a3bc781060c29c121901cfb`, the accepted predecessor certificate's `index.json` has SHA-256 `f5a388a22abd988e67d53d3103c506d9b4bbb91351a3119746ec7295ab543184`. Its `provenance/external-artifacts.json` entry pins exactly 16,567,834 bytes with SHA-256 `de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a`, equal to the inventory used here. The predecessor extractor and its report explicitly checked the complete 6,019-member portable certificate. The independent Git-object binding avoids relying solely on the extracted file's own claimed provenance.

For the runtime, I reread the official Lean release metadata through GitHub. Release `447243369`, tag `v4.36.0`, asset `755416458`, pins the Linux archive size 607,649,028 and digest `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`. These agree with the retained reauthentication report. I inspected the reauthentication script: it hashes the original archive, checks the official asset identity, compares every distribution member with the archive, checks link targets and exact member-domain coverage, and reports errors explicitly. The report honestly describes a new reauthentication, not a reconstruction of a lost original download receipt. The final qualifier rechecks the present retained runtime members against that authenticated inventory.

## Why the provisional runners do not close the gate

`diagnostic.py` was explicitly designed to obtain real compiler diagnostics before all runtime/external checks were finished. Its EndComparison exit-zero result is useful progress but cannot replace the final gate.

`compile_one.py` uses the unchanged common strict compiler function, records whether source matches HEAD, checks actual imported bytes against qualified inputs or prior fresh outputs, and saves six fresh facets. It deliberately does not require the source to equal an immutable published commit and excludes only its one current root. It also does not by itself recursively revalidate the imports used by all prior progress receipts against the final environment. Those limits are correctly disclosed by its progress-only status.

The common files are unchanged: `ci.py` hashes to `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`; `lean_gate.py` hashes to `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.

## Checks added by the reviewed final driver

The final driver requires the exact action and exact ordered seven implementation names plus Audit. It binds them into its method record. It requires HEAD to equal the supplied commit, compares the owned source, scanner, manifest, configuration, and common gates with that commit's Git objects, and checks every inherited current project source using `git archive`. Remote publication of that supplied commit remains an independent check; local Git equality alone does not establish publication.

It admits the eight freshly built prerequisites in dependency order. For each, it verifies the original progress method/receipt hashes, source, compiler hash, exact compiler and gate commands, all six output hashes, and the original imported-byte map against the final trusted-input set and earlier verified prerequisite outputs. It also retains their logs and receipts. This closes the concrete transitive-admission gap in the one-root progress runner.

It creates private dependency views and excludes all eight owned basenames and companions together from every relevant lookup location. It verifies the current source import closure and uses an actual native dependency lookup to check the resolved inherited modules. It performs complete pre/post hashing of the expected runtime, external, project, script, source, and prerequisite inputs; records private and input link identities; checks the runtime domain and link targets; and requires the before/after authenticated inventories to agree.

It invokes the unchanged common `_strict_check_seeded` once for all eight owned roots. The common code compiles in dependency order with warnings treated as errors and records exact source/import/output/log hashes. The final wrapper checks each successful record's command and compiler, validates its actual imports against the authenticated environment and earlier fresh owned outputs, checks its complete six-facet output set, and rejects links or shared output inodes. The completion record explicitly leaves independent audit and original-contract acceptance pending.

Normal compiler failures remain failures and retain the original records. An interrupted or invalidated run cannot be treated as accepted merely because some earlier root passed. The exhaustive audit scanner must run on the exact final strict Audit log, not on a combined console containing repeated incremental and strict audit outputs.

## Latest repository instructions

I read `AGENTS.md` and `docs/build-cache.md` at main revision `8025fe6e`. They retain the existing fresh-root, exhaustive-audit, and independent acceptance requirements, keep the pinned common drivers unchanged, and explicitly state that existing branch-specific validation recipes remain valid and unchanged.

Accordingly, this already reviewed branch-native recipe can retain its authenticated compatible artifact baseline. The new `local_ci.py` wrapper is appropriate for later common local/cache operations; it is not a reason to discard compatible manually preserved progress or accidentally begin a cold project rebuild. The Mac provisioning rules do not require copying or mutating the existing Linux producer. The final integrated source commit must still be checked after latest-main integration, even when that integration changes no mathematical or pinned common-driver bytes.

## Remaining acceptance work

The final repaired/integrated commit must be verified through GitHub. All eight roots must actually pass the fresh run, with unchanged authenticated inputs and matching outputs. The original strict logs and receipts, complete actual-origin axiom transcript, all 44 required public types and ten definition bodies, and the source-contract review must then agree. Those records must be durably preserved before action promotion. No compilation or mathematical acceptance is granted by this methodology review alone.
