# Independent review of one 10,000 MiB scoped-validator trial

Status: approved for one bounded resource-only trial at the exact commit below. No complete Audit or mathematical acceptance is granted.

## Exact reviewed source

Trial commit: 0d695c0240c818eeca2472b18e278925a3099425.
Trial tree: dece6b33bfd7061c6b4eb0c4fd2bd169d45808d6.
Sole parent: 4e224fb62480570f0f8e6fe581c974ee676ac762.
Parent tree: a0265954a52c8be2b2e8292022978e2f44e7d2c3.

The sole changed path is tools/lean/relative_universal_validate_f0de.py. Its mode remains 100644. The old Git blob is 6fac5ab0cefa8c230ef9ee0c7a75e662548e9f16 (24,759 UTF-8 bytes; SHA256 d7ce3092d7580901b927eaa5c920bacbbb1518857af3a5b21579c0fa3581eaa1). The new blob is a8f43aaa42a6b2ab80c258a3957697d15ab78301 (24,760 UTF-8 bytes; SHA256 2394163aa8ad042b5f7dfa795b08e806c0e6f83694dc21e9e5a890e1e52c8f26).

Exactly line 496 changes the final argument of ci.strict_check(repo, state, run / "plan.json", run, 6000) from 6000 to 10000. I independently fetched both complete texts and verified that reversing this unique substitution recovers the whole original byte for byte. I also fetched the immutable commit and recursively compared each changed Git subtree. There is exactly one changed leaf; all 79 other comparison-frontier entries or subtrees are identical. In particular, the full JainFirst source tree, ci manifests, .github workflows, blueprint, toolchain/configuration, and common ci.py are preserved. No telemetry or expression-format change accompanies this candidate.

## Observed failure establishing the reason for a trial

After workspace recovery, I independently streamed the original provider-pinned artifact from failed run 48485293149, attempt 1, artifact 16374840669. I checked the ZIP's 26,862,186-byte size and SHA256 fbf34f75806795692d0ec58847b17fb5b6815e996cbb6781ac9ce4971fd86dbb, its two distinct members and CRC, and embedded TAR SHA256 fd6e029776e015ec4f1faafc56c9502aac42b20dfc5d3ddde72732afd7cb380f. The TAR contains 284 regular members. I did not extract the giant log.

The exact Audit log is evidence/common-strict-run/logs/JainFirst.Unconditional.RelativeContinuationUniversal.Audit.log: 168,908,071 bytes, SHA256 4d9254da9c99c2cf7c20f90e3c42072b2dfb625998c4d28f26c5af50017a9723. A bounded scanner tracked physical lines across chunks, hashed and counted all log bytes, and retained complete PHASE records only at actual line starts. It found 128 phase records. The final record, at byte offset 168907638, is kernel_type for JainFirst.Pairwise.NativeRelativeContinuationUniversal.moving_section_surjective_of_fredholm in the Section module. It is followed immediately by an uncaught lean::memory_exception at interpreter.

The archived Audit receipt independently confirms -M6000, exit -6, inputs_stable=true, source SHA256 9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31, and the same complete log hash. The context binds proof source 4e224fb62480570f0f8e6fe581c974ee676ac762 to provider event merge 1f2fae2bbd650ab5ac96838c498158210f2837e3 and the original controller, common helper, and compiler hashes. I independently hashed the archived Audit, owned validator, and common ci.py and found the exact reviewed bytes.

I reread the exact Audit source around this marker. The marker follows recursive-axiom collection and its whitelist checks and precedes construction/emission of the required full kernel-type row. The diagnostic localizes the failing phase; it does not distinguish the last allocation within repr, indentation erasure, pretty formatting, JSON construction/compression, or output. Large log size alone was not the basis for this recommendation.

The independent bounded diagnostic is saved as evidence/hosted-4e224fb6-48485293149/independent-referee-bounded-diagnostic.json, SHA256 52eafb51f72f58790dbad7c6091574e7ce96eaac6cb6b0a735cf0a16620da215. Its proof_acceptance field is false. The monitor's separate original-archive scan reported the same final phase, log hash, and error.

## Preserved proof checks and future receipt identities

The exact whole-file inverse preserves the compiler and common-helper pins, original provider artifacts, source/import/output cohort qualification, changed-source descendant classification, greater-than-80-fresh guard, complete fresh roots including Audit, package/configuration checks, contribution manifest, and independent exhaustive-audit/contract gate.

I independently read the pinned common ci.py, Git blob e54aab6a61d786c96d0ea94301f92240e4296ae5, SHA256 8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be. It still creates a fresh isolated project namespace excluding owned cached outputs, compiles in dependency order with -DwarningAsError=true and -j1, blocks descendants of failed owned imports, verifies source/dependency stability, and records compiler/source/input/output/log hashes and exit status. The only resulting command change is -M6000 to -M10000.

All six implementations and Audit9746 remain exact. Every actual-origin, public/private/generated, declaration-kind, full raw kernel-type, recursive-axiom, and final-count check remains present. No assumption, witness, mathematical scope, warning policy, kernel check, or acceptance rule changes.

The new run must bind its actual source commit, producer, run/attempt, original artifact, and compiler command. Its context must record controller_sha256=2394163aa8ad042b5f7dfa795b08e806c0e6f83694dc21e9e5a890e1e52c8f26, archive that exact controller, and show -M10000 in the fresh invocations. Prior failed receipts cannot certify the new execution. No future receipt, output hash, or successful Audit is inferred here.

## Resource meaning and capacity limits of the evidence

Pinned Lean source at 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, src/Lean/Shell.lean (blob eda810d0d63b4ece906150f9a26462614991c25d), parses -M and multiplies by 1024*1024 before Internal.setMaxMemory. src/runtime/memory.cpp (blob 153c3891360590e81d14974f234b0c108e292745) periodically tests peak RSS as a fast path and then current RSS before throwing memory_exception. The new budget is 10,485,760,000 bytes, compared with 6,291,456,000 bytes previously. It neither reserves memory nor raises an operating-system or cgroup ceiling, and sampling does not establish an exact measured peak.

The unchanged common Lean CI workflow at 4e224 already uses --jobs 1 --memory-mib 10000; common ci.py's build default is also 10000. Both workflows use ubuntu-24.04. Current repository metadata identifies a public repository, and GitHub's official standard-runner documentation lists nominal 16 GB RAM for that public-repository label. These establish the existing project budget and advertised worker class; they do not prove that this Audit fits the budget.

The retained original provider metadata identifies job 148942538708, runner_id 1000001172, runner_name "GitHub Actions 1000001172", label ubuntu-24.04 and the GitHub Actions runner group. It supplies no observed RAM, effective cgroup limit, available headroom, or peak RSS. The separate diagnostic worker's total memory cannot be substituted for any of those missing original-worker measurements. No such substitution is made in this review.

## Recommendation and remaining gate

The observed Lean memory exception under the exact 6000-MiB invocation, the narrowly reviewed integer change, the existing common 10000-MiB budget, and the documented public hosted-runner class support one bounded trial retaining the complete original raw expression output. This is an empirical resource experiment; success and effective headroom are not guaranteed. No additional telemetry or workflow change is proposed, so the trial remains exactly the reviewed one-line source change.

I approve publication and execution of this exact trial commit for fresh validation. I do not approve repeated blind budget increases or a replacement expression encoding on the strength of this source review. Any further repair must respond to its actual evidence.

Core acceptance still requires fresh complete implementations plus Audit, the original provider/source/compiler/config/input/output bindings, exhaustive actual-origin/kind/public/private/generated coverage, all twenty complete required kernel types, the permitted recursive axioms only, and independent original-contract review. The seventh module and its 24-head/constructor/body audit remain inactive pending the separate later gate. Live blueprint status remains unchanged.

## Primary sources

- https://github.com/gexahedron/unit-vector-flows-lean/commit/0d695c0240c818eeca2472b18e278925a3099425
- https://github.com/gexahedron/unit-vector-flows-lean/blob/4e224fb62480570f0f8e6fe581c974ee676ac762/tools/lean/ci.py
- https://github.com/gexahedron/unit-vector-flows-lean/blob/4e224fb62480570f0f8e6fe581c974ee676ac762/.github/workflows/lean-ci.yml
- https://github.com/gexahedron/unit-vector-flows-lean/blob/4e224fb62480570f0f8e6fe581c974ee676ac762/.github/workflows/relative-universal-onto-f0de.yml
- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Shell.lean
- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/runtime/memory.cpp
- https://docs.github.com/en/actions/reference/runners/github-hosted-runners
