# Independent recovered-artifact qualification: PR 27 and PR 29

Both original GitHub Actions evidence ZIPs qualify as compiler evidence. This review is independent of the original producer and performs no fresh Lean invocation. Mathematical original-contract/manuscript acceptance and current-main integration acceptance are separate gates.

## Provider and immutable execution identities

PR 27: [run 47686191968](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47686191968), attempt 1, job 146209299934, completed successfully 2026-12-06 19:18:06 UTC. Proof `c9be449c6d3103d08601bcdc45b450d0fd34b081`; helper `b6666491bcf58e9893db240b68bb290a7233d1ae`; executed merge `f57b94cd23dac645cea8f6c4898a72ee1ac1c736`. Artifact 16005450004, 15,264,148 bytes, SHA256 `6fbac82bc070a492acc62692abe4df28fee3b4b9c61bc8ea4b63bd1cbeb2466e`.

PR 29: [run 47693632636](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47693632636), attempt 1, job 146221527580, completed successfully 2026-12-06 20:30:50 UTC. Proof `b0a2203d84536b0c0c52fdd2e90c59771f721109`; helper `efa0437ae68fccc8b40e94217615b2c9f0ab6f82`; executed merge `abde83ebf1705460e3bf055504af73578df8c6a6`. Artifact 16007971033, 16,599,791 bytes, SHA256 `d0949f00ee35ca67dac798660918ad9fecfb1839c5fe1d3af99af0453684800f`.

The GitHub connector's live provider API and successful archive downloads establish run and artifact identities. Downloaded ZIP bytes match the provider's exact size and SHA256. Both artifacts were unexpired at inspection and expire 2026-12-20. GitHub Git data confirms each executed merge has its helper as a parent; comparison from helper to executed merge reports zero changed files, so packaged helper authentication covers the actual executed tree.

## Independent checks

The standalone verifier `draft-evidence-check.py` executes no archived helper code and never modifies a checkout. It rejects duplicate JSON keys, duplicate/unsafe ZIP paths and symlinks. It rehashes the complete inventory: 5,179 manifest-listed files for PR 27 and 5,309 for PR 29, with exactly `manifest.json` outside its own inventory.

All 12/13 packaged helper files respectively match the exact public helper Git blobs. Every proof snapshot and the three root configurations match the immutable public proof commit. All 2,111/2,147 selected project source blobs and their actual ordered import headers are checked against the closure. Every selected successful receipt has stable before/after inputs, the pinned Lean 4.36 compiler identity, its actual bound compiler log, and matching direct-import source/output bindings. Project imported output hashes are bound recursively to producer receipts. All 18/48 actual owned binary output parts are independently rehashed.

Every owned root has the exact `-j1 -M10000 -DwarningAsError=true` command, empty project/package options, a successful fresh-compiler source-replay receipt for this exact run/attempt/merge, six complete output parts and a clean strict log. No owned root uses a memory retry. PR 27 checks three fresh roots; PR 29 checks eight.

The verifier independently reconstructs the changed-source policy from the exact baseline/source Git diff and all 28/60 affected descendants. It independently recomputes their recursive source-DAG fingerprints, including ordered imports, all supplied source/configuration fingerprints, package options and the compiler. This binds every affected receipt to the current immutable input closure rather than only direct imported output bytes.

The audit sources were manually inspected: both import every owned implementation publicly and with `import all`, enumerate the full non-exporting environment by actual originating module, recursively collect axioms for every declaration, and enforce the exported declaration kind/owner/visibility of all required public heads. The verifier independently parses and crosschecks both the per-declaration records and origin summaries. PR 27 contains 42 declarations, including 12 private declarations, and 20 required public heads (18 theorems, two definitions). PR 29 contains 39 declarations, including four private declarations, and 18 required public heads (16 theorems, two definitions). Every recursive axiom set is confined to `propext`, `Classical.choice` and `Quot.sound`.

Both archives bind 8,274 official external cache modules and 49,644 output-metadata parts to the pinned locked package revisions, bootstrap identities and successful command logs. The verifier checks external source/configuration snapshots and all consumed external source/output-metadata bindings.

## Input compatibility at main

At local main pin `593052507d7f88863ef1cd9f50716335689e3ef6`, all consumed project inputs and root configurations match the original proof commits, apart from the draft modules absent from main: PR 27's Convergence and ApplicationsAudit, and PR 29's Energy, IndexCap, Index, SelectedInvariants and InvariantsAudit. The already incorporated Recovery, Class and LocalWeights sources match the checked archive bytes exactly. GitHub main pin `25694376e700cbfdee1895a245bcbdd040a5d0d9` is two commits later and adds only an unrelated cylindrical source plus coordination/evidence. Thus the original compiler inputs remain compatible when exact missing modules are restored. Recheck this condition against the eventual integration head.

## Limits and publication gates

Inherited project binaries omitted from these ZIPs are receipt/output bound, rather than independently rehashed. Official external binary caches are an explicit pinned inherited foundation, rather than a new independent binary rehash. This is not a fresh whole-project kernel replay. These scope limits match the original intended evidence model and are explicit in the machine-readable reports.

The ZIPs contain producer acceptance candidates and no independent acceptance, mathematical review or postflight documents. The old PR 27 review/package paths do not exist on this Mac. This independent compiler qualification replaces the missing artifact-review step; a separate mathematical original-contract review and a guarded status/evidence integration remain required. No blueprint status, source, Git branch, PR or CI run was changed by this audit.
