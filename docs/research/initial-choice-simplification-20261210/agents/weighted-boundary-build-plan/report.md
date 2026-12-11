# Weighted-boundary build feasibility

**A current native Lake checkpoint is available; PR185's legacy raw packet is not the only option.** It is a metadata-compatible candidate, not an accepted restored basis: this pass did not download its archive or verify its exact internal ABI/module inventory.

The prospective generic implementation plus exhaustive audit can have **zero inherited JainFirst dependencies**, provided its actual imports remain within the checked external closure. It must compile its two new owned modules, not PR185's 3,331 project ancestors.

## Linux candidate and current workflow limitation

Use the successful main producer [run 48480698927 attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48480698927), job 148933227313, source bb6957099011e07b7776e223e38c2c3403485c2c. Workflow .github/workflows/lean-ci.yml uses Ubuntu 24.04. Artifact lean-checkpoint-1 /16371348243 is 1,651,028,286 bytes; provider SHA256 423bef70e569ea12236db8f2b45c11a1d6f38780ecb6f96cfab84a1aefa7fd22, unexpired when inspected. Provider metadata confirms successful native pack/upload steps. Its ci.py, lean_gate.py, workflow and all three configs are byte-identical to current 5248247e. The unchanged packer writes jain-lean-checkpoint-v1 cache/progress, not the legacy raw schema.

Expected Linux identity: Lean 4.36.0 x86_64, compiler db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00, Lake 5.0.0-src+611c117, ABI 46bc52e7df9951794fac271d46a5013a. This expected identity comes from the actual PR185 Linux receipt and matching configs. The selected checkpoint's own identity, executed-workflow SHA and coverage still must be authenticated from its archive; they are not guessed from a PR merge or artifact name.

The live cache API returned zero main-branch Actions caches and three caches on unrelated PR/branch refs. Those are not automatically visible as a common new-PR baseline. The current Lean CI exposes ONLY modules/contribution dispatch inputs: **no restore-run input or artifact autofetch**. It always runs Lake incremental compilation before fresh checks. Adding a manifest or citing raw-qualified receipts therefore does not prevent a cold dependency rebuild.

Cheapest prospective authoritative route: a separately reviewed bounded Linux restore step using the existing driver, then the unchanged two-root fresh/audit path. For example, after pinned toolchain/locked package preparation:

~~~sh
python3 tools/lean/ci.py fetch --repository gexahedron/unit-vector-flows-lean --run 48480698927 --attempt 1
~~~

This command was NOT run. The main producer satisfies fetch's default main-push policy, so no allow-pr exception is needed. Restore must authenticate the complete inventory and exact ABI; Lake then validates current source/import recipes. Inspect missing external coverage before permitting an unexpected large rebuild. Preserve pinned drivers; do not translate raw receipts or invent traces.

## Work and storage bounds

Checked imports: TauCeti.Geometry.Manifold.Boundary.OneDimensional and Mathlib.Topology.LocallyConstant.Basic. Their actual authenticated closure contains 3,971 external modules  / 23,826 parts: 234 TauCeti, 3,447 mathlib and 290 other pinned-package modules, with zero inherited JainFirst modules. The requested Mathlib.Algebra.BigOperators.Group.Finset.Fiberwise is absent from the pinned source and must not be assumed.

With compatible complete coverage, new work is one implementation plus one audit. Common CI builds both incrementally, then re-elaborates both freshly: 12 fresh owned companions. If the official mathlib cache supplies the other 3,737 modules but no TauCeti progress is reused, up to234 TauCeti modules remain. With no admitted external progress, the conservative bound is the 3,971-module external closure. Neither fallback was started. Actual new source headers may enlarge this scope and must be checked first.

Authenticated six-part metadata totals 3,091,326,843logical bytes for this closure; no compiled-part contents were read. This excludes C/native objects, sources/Git, traces and cache overhead. Fetch may temporarily retain both the 1.65 GB provider ZIP and checkpoint archive; its uncompressed size remains unknown until inventory inspection. New proof-output byte sizes are unknown before implementation. Inventory records available filesystem bytes only as an observation. No du/APFS clone total is treated as guaranteed free or reclaimable space.

## Warm Mac alternative

Existing rooted-boundary and initial-relative-law bases have warm locked packages, real trace files and all 6 parts for both direct imports. Their Darwin arm64 Lean4.36 compiler is a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e; all 3 configs match. Their recorded diagnostic plan commits are base-only and are kept distinct from current published Git heads in inventory.

The current checkout has no .lake. The default shared native cache at git-common-dir/jain-lean-cache is absent, with no JAIN_LEAN_CACHE override. Donors have no .lean-ci/cache. Their manual progress is not automatically a populated new Lake content-addressed cache.

After fresh owner/worker coordination, a packages-only provision.py preflight and strict APFS clone is a possible cheap local diagnostic route. Do NOT include project outputs or use an ad hoc full .lake copy/shared mutable build directory. Package .git directories are self-contained without alternates, but full provisioning cleanliness/link/current-identity checks and idle acknowledgement were not run/reconfirmed here. Default provisioning selects all 10 locked packages, not just this smaller closure.

Every seed remains UNQUALIFIED-DIAGNOSTIC-SEED. Use local_ci.py consistently to recompute current recipes and obtain private fresh outputs. Linux checkpoints cannot be restored as Darwin caches. Cache reuse alone grants no mathematical acceptance.

## Standard acceptance scope

Use one unique action manifest with one new implementation and one exhaustive audit. Avoid configs, umbrella or deletion changes, which deliberately broaden the planner to all project modules. Changed tracked Lean sources are included regardless of manifest; explicitly include uncommitted local modules. Verify the plan is exactly the two intended roots and actual dependency closure is external-only before compilation. Keep one worker/thread and standard 10,000 MiB cap.

Preserve exact source/run/attempt/checkpoint identity, all fresh compiler input/output/log hashes, exhaustive actual-origin/generated/private/public-kind/Std3 transcript, and independent original-contract/artifact/provenance reviews. This is the existing common fresh path, not a bespoke raw replay or a new receipt framework.

## Imminent acceptance-only integration

Classic protection was checked with the personal CLI after the GitHub App returned 403: /branches/main/protection returned **404 Branch not protected**. The parent separately checked effective rules: only deletion/non_fast_forward, no status-check requirement. The protected=true flag is therefore not a required Lean-CI check.

For already independently checked PR185/PR162 source/evidence acceptance integration, recommend **[skip ci] on the acceptance-only PR head AND final merge/squash commit**. Preserve dedicated Linux receipts at their actual historical source/run/attempt/artifact plus current-source/import/config compatibility. The parent reports PR185 independent 32 checks PASS; this feasibility pass does not repeat that acceptance or the PR162 review.

Document that default Lean CI was intentionally skipped, never passed. Do not relabel an old receipt's producer commit as the integration commit; preserve workflows, guards and proof bytes and obey the structural branch rules. If status rules change before merge, recheck: skipped required checks remain Pending. This avoids redundant publication CI, not needed checks for a new weighted-boundary proof.

The parent verified [GitHub skip-marker documentation](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/skip-workflow-runs). No skip commit, merge, cancellation, dispatch or workflow change was performed here.

## Provenance

Read-only feasibility by /root/trine_artifact_review, 2026-12-10, baseline 5248247e on codex/initial-choice-simplification-20261210. No models/subagents, Lean/Lake execution, provisioning/copies, compiled-part bulk reads, archive download, job, canonical edit, commit or push. Only this report and inventory.json are written. Inventory pins controls/configs, native candidate provider metadata, warm-base receipt/trace observations, counts and remaining qualifications. This is separate from ongoing independent PR185 acceptance and from the author's earlier PR185 controller work.
