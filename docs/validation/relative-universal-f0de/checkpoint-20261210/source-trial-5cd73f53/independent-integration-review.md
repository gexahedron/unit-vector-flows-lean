# Independent concrete integration and trial review — 5cd73f53

**Verdict: source-trial and tree-preservation review passed; seven-origin proof acceptance remains pending.**

I independently verified the provider commit records and reconstructed both complete Git root tree identities from hash-checked raw tree objects. Integration commit `479581149593ddd8e8c204ad4a457974d8bbc7b8` has exactly parents `1d89816b0a0353ac05a1532a615c792ddb71172f` and current main `188fe6093c418124f56034e20da6e59f71b024e6`. Its root is `ec5bc484b0835b1d42c621fd10a8474c3e2cd66a`. Child `5cd73f5326817b89e84338192a478bccaa5c6f7b` has that integration as its sole parent and root `67387f034030a109273c09e698c0b647acb4cb78`.

## Exact preservation boundary

Starting from main's root `61729b0d6bcb1c83d0ef026c8ad3b32d30597a12`, inserting only the following five previously absent owned paths reconstructs the integration root exactly:

- The owned Lean directory, tree `7d101ab7e970e3b26457b45d3dc517455b6008ad`, identical to the failed 1d proof's eight-source directory.
- The owned documentation directory, tree `eb1532910747f4b1ae6e3ef4b7fee8419ae10428`, identical to reviews checkpoint `1e268a0821cfa00174c02043f65f9192b6074277`.
- Dedicated workflow blob `2c7e3636d9c61c5ae6761ea4079b055c9727e99a`.
- Seven-root manifest blob `dd77562224b44f02d2f12ea8f7b491b273c0a2fb`.
- Owned validator blob `a8f43aaa42a6b2ab80c258a3957697d15ab78301`.

The last three entries match the failed proof exactly. Every main entry outside those five additions is preserved, including current peer sources, blueprint, coordination, paper and shared controls. This conclusion uses complete root-tree identity and checked ancestor/sibling preservation; it does not rely on a capped provider compare response.

Applying only the consumer replacement `58b79fcbd3b0a41252eb455bac7e13d2c4e751b2 → d6fe1c09df8dbb83c7d60d193769756b1d92f564` to that reconstructed root gives the child root exactly. All other implementation files, the Audit, workflow, manifest and validator remain unchanged.

## Source trial

The new consumer is 14,985 UTF-8 bytes with SHA256 `440d9afcb8ebb6e1886dc182f7fc99bc50a0f9867a77954f4dd45b1cf38c81c3`. I rechecked that removing precisely the explicit arguments `δ := δ`, `planes := P.reference.planes`, and `Z := ReferenceJet (RemainingDart edge)` recovers the entire failed 1d source, including its statements, hypotheses, selected packet, literal section, positional core application, instances, diagnostics and resource limits.

The mathematical source-level assessment remains the separately preserved review `41c1baabbbf367426ab8a0bb624f4a48028a938e` (SHA256 `7478c31853cbe182001928978885c20f8809d2ce1bf383aee65d6dae08bb44a2`). Explicit specialization is an elaboration-order trial. The prior timeout does not prove that the underlying dictionaries differ, and this review does not predict compilation success.

## Evidence and remaining gate

The independent machine receipt is Git blob `dbfbc2c69fa542904b8d30d366afd7e948ca7f2c`, 10,862 bytes, SHA256 `c2076bb1790ec9250a8abb73375a9fe420499c789f33be5cf97aa01d0036cad1`. It includes both provider bindings, each changed ancestor tree, all eight prior source fingerprints, the exact source inverse, and preserved main roots. Twenty-seven raw trees and eight source blobs were independently rehashed. The temporary object store lacked the prior consumer blob body; its already independently reviewed exact UTF-8 text was restored only to the referee's temporary directory and rehashed to its original blob identity. No Git objects, index, refs, live sources or metadata were changed by this verification.

No publication-helper exception was introduced. Fresh validation on this integrated head must still provide the original provider-bound artifact, stable compiler/source/import/output receipts, all seven origins, 24 required full kernel types, the complete packet constructor type, the literal sectionMap body, exhaustive declaration/export/kind accounting and recursive axioms. Those actual elaborated payloads must then satisfy independent original-contract review. The earlier six-origin acceptance does not discharge this seven-origin gate.
