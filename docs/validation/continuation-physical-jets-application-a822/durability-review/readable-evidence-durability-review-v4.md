# Readable evidence durability review

**Status: readable evidence durable; raw Git replica not accepted/published.**

At commit `0364cf8b7e03b7c85b85f1efd2cfc10b426c18b3` (root tree `180673dc596e6904eb6edd81e0efd0a74023572a`), all **48 primary readable files** match the frozen commitments: 8 attempt-04 audit/receipt sidecars, 29 final-review files, and 11 safety files. All nine supplied complete nonrecursive Git trees independently reproduce their canonical object hashes, and the root-to-evidence directory chain verifies.

The frozen expectations SHA-256 is `9bc42d24af4ebe955d6c349438fcde8b75f17f0c002da5a757fc8ec1f71fc3af`. The authenticated snapshot bundle is 47,531 bytes, SHA-256 `4c1b46373f4da3cb0b355bcb969d6fb0070e0cfaab88713816c48cec3344ee83`. The original full-archive checker and part commitments remain unchanged.

The durable files preserve the accepted evidence for proof `e5c73b8dd1ce617983554552d2610fa97e990345`: 13 fresh roots passed, 217 actual owned declarations audited, zero owned axioms, and recursive axiom dependencies limited to `Classical.choice`, `Quot.sound`, and `propext`. The independent original-contract review requires **Conditional** status relative to the four original predecessors; it makes no unconditional Jain-conjecture claim.

The exact attempt-04 subtree contains **zero raw ZIP parts and no artifact.json**. The original packet is separately identified as authenticated Actions artifact `16311777131`, SHA-256 `f41d525f6d27472a4cf856fa3a93ab5331bfa4e1615cc6bc83dc64bffc200d02`. Raw Git replication remains pending separate explicit approval and the unchanged full-archive review. This receipt authorizes no blocked upload.

The shared host went offline after the frozen-comparison check and snapshot save. Canonical tree verification then completed in the independent functions runtime with known-vector-checked SHA-1 and SHA-256 implementations. The attempted new local reviewer file was not saved; this complete receipt is supplied directly as text. No binary was downloaded or uploaded, no compiler ran, and this reviewer made no GitHub mutation. This scope covers 48 primary files rather than all 74 files in the publication update; integration-source and blueprint-candidate reviews remain separate.
