# Independent mathematical and raw-evidence review: continuation finite energy

Date: 2026-12-09. Reviewer: paper_review.

## Verdict and scope

Accept the proved finite-energy implication for the original action `continuation-maps--breaking-finite-energy`, with the original three prerequisites retained. The successful compiler output and the actual elaborated public types and contract bodies agree with the source-level review. The appropriate blueprint status is **Conditional**, not an unconditional closure of the complete continuation construction or Jain conjecture.

I personally read all 24 actual public type rows and all three actual contract-definition bodies in the successful raw Audit transcript. My independent, non-author mathematical review covers `PreglueLp`, `PreglueComponents`, `Paper`, and `Audit`. I authored the original `FramedEnergy`, `Compact`, and `Moving` implementation, so my reading of those three modules is not their independent author-separated review; gap_review supplies that review. The successful fresh compilation does not replace these mathematical reviews.

The earlier source review is retained at [original-contract-source-review-51e49d24.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/20b868d60aa167af5f67afb67960cd15dc837ff2/docs/validation/continuation-finite-energy-4210/original-contract-source-review-51e49d24.md). This document supplies the final review of actual successful output and its provenance.

## Exact successful producer

| Item | Reviewed value |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Proof head | `51e49d24ecccd52574698a52f4e85145214fe64a` |
| Proof-head tree | `5abc929e706cf91993bdd70e8271b887e76384a9` |
| Actual checked and executed-workflow merge | `dbdeb666c1a4cbc3966ad3f00c1b34323887a8e2` |
| Actual checked tree | `1d96179ac1300193406fb53ee278ad0323d2fa9d` |
| Ordered merge parents | `cb37c63a01284fb9bf0df76d21f2e44d7a368bf6`, then the proof head above |
| Producer | [run 48325027182, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48325027182/attempts/1) |
| Successful job | `148377659765` |
| Artifact | `16297263218`, `continuation-finite-energy-check-4210-48325027182-1` |
| Original ZIP bytes | `3900692` |
| Original ZIP SHA256 | `060c7cdd2c9929d06c142a7fb8c865fced401eec915492c5cbee85ca84d947b7` |
| Manifest SHA256 | `f7935481bb8920760d05456153991cd11966e26f61f5c754bcb7a832ddfc877c` |
| Raw Audit log SHA256 | `97af544db6e687c348ea311b87d9d11693e128b6f33e71c72ad317a92cf0301e` |
| Strict-results SHA256 | `f861c1713458f4cba0bbdf72212f04b6aa0ce3d91aedb5660b3468ec0400780c` |
| Receiver spec SHA256 | `8f971e7ce5f2723bddcb5d3e84efa120c78819b8636855335cd22ac2c288f760` |
| Frozen receiver SHA256 | `f4676a9f94a130f27e01475ce3cd4bf315f008f14737ad35f5f8aa3781258561` |
| Successful receiver report SHA256 | `4c1a5bb7e91682a360416606c1f6171524110c65f821cbb06b710de321ba23bc` |

I independently fetched the provider's attempt-specific run and jobs, run artifact listing, actual merge commit and its root tree through the authenticated repository connector. They confirm completion/success, attempt 1, the exact head, job, artifact byte count and ZIP digest, and the actual ordered merge parents. The newly fetched root response has SHA256 `04c9afd64fcb338e66e78bfad7ad06cc5d2ad1431b81b365ecb7ad17f3dceecc`, identical to the retained authenticated root response.

The frozen receiver exited successfully and reports `original-scoped-common-checker-evidence-reviewed`. Its acceptance boundary explicitly leaves original-contract/type semantics to separate mathematical review. It checked the original three-member ZIP envelope, inner archive checksum, identical outer/inner manifests, all 71 manifest-listed payloads plus the inner manifest, source/workflow/producer identities, the common-checker receipts, and actual raw audit records. It executes no artifact code and performs no cache restore or proof compilation.

## Independent source and tree binding

I independently checked both complete derived Git inventories against Git's recursive object traversal and rehashed every raw tree body using the Git tree-object header.

The proof-head inventory contains 17,601 entries and 756 distinct tree objects. The actual checked/workflow inventory contains 17,641 entries and 758 distinct tree objects. Both checked/workflow inventory files are identical; their SHA256 is `d61154ae05a427fc0a5110d2b2251ca604c358b76b8d8e55b554dad6be22c889`. The latter inventory is bound to the exact authenticated root response above, and all tree SHA1/SHA256 receipts and complete entries matched.

All 16 independently retained source/control files have the reviewed SHA256 values and Git blob identities in the actual checked merge tree. This includes all seven Lean roots, the exporter/workflow, the contribution manifest, common checker/gate, toolchain, Lake configuration and dependency lock. The explicitly labelled derived inventory does not purport to be an original recursive GitHub API response.

| Lean root | Source SHA256 |
|---|---|
| FramedEnergy | `334778ff209113dd6d306f4b5a15df666db894a7d616b75f2aa04494e978a4e2` |
| PreglueLp | `76e8fc9b30d574361fb1e4ed0c919831bc0f296b4493ac48fda8ea07ec7edf6e` |
| PreglueComponents | `ddaf47bdc4c058bac26b15c406b035fe35d3eb950967baf7c664811613558774` |
| Compact | `2d44b4330bbd8e37fd7972d57c77d300b8d62e653f1f2a921114d9a7cb4189fa` |
| Moving | `4201a64293f6a958095d80bb407d95c1a3e3ada085cf6ea14dd1af1c5cde805f` |
| Paper | `695807494c2e6006923b63d31ae59aab023561c6feaecf1aec3711496666ad71` |
| Audit | `b24bb57dde9a77f8f915be8e80ca18f7b011903943c8ec461e65be1389088d79` |

The four diagnostic source repairs since `a85dae74dca74188be2acc09288f8dc205b528cc` were already reviewed in the preceding source report: two localized unused-instance omissions, a literal function-composition simplification, wrapper let reduction, and expansion of the original full moving-model notation in variable declarations. They do not change the final mathematical contract or weaken compilation gates.

## Fresh compilation and cache boundary

I independently read and checked all seven strict-result records. Each has exit code zero, status passed, stable inputs, the pinned compiler hash, and `-DwarningAsError=true`. Each source hash matches the current spec. All 42 fresh output facets and all seven module logs were independently rehashed from the extracted packet. The six implementation logs are empty; the Audit log is 116,045 bytes and matches the digest above.

The compiler is Lean 4.36.0, with executable SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` and ABI key `46bc52e7df9951794fac271d46a5013a`. The original common checker/gate and their fresh owned-root checks are unchanged.

The actual producer reused a compatible task-owned Actions cache, recorded as `lean-v1-46bc52e7df9951794fac271d46a5013a-finite-energy-4210-full-48169698680-1-03eb4d26063597f8102b1e887580ea3285be22c9-1`. Its stable inherited inventory contains 40,092 file records. The scoped packet retains that complete inventory, not duplicate raw bodies for every inherited dependency. The conclusion relies on the reviewed ordinary content-addressed Lake/common-checker cache provenance; it does not claim that every repository dependency was independently recompiled in this run.

## Actual audit completeness

I independently parsed the original Audit log and checked uniqueness, exact required-public membership, matching owner/kind/type fingerprints between PUBLIC and AXIOMS rows, all per-origin and global totals, every recursive axiom set, and complete non-omitted contract renderings.

| Actual implementation origin | All declarations | Private | Exported | Required public heads |
|---|---:|---:|---:|---:|
| FramedEnergy | 10 | 6 | 4 | 3 |
| PreglueLp | 13 | 8 | 5 | 5 |
| PreglueComponents | 11 | 6 | 5 | 5 |
| Compact | 25 | 8 | 17 | 4 |
| Moving | 47 | 21 | 26 | 4 |
| Paper | 23 | 15 | 8 | 3 |
| Total | 129 | 64 | 65 | 24 |

There are exactly 21 required theorems, three required definitions, three printed contract bodies, six origin summaries and one total. All 24 required heads occur in the actual-origin scan, are exported/nonprivate and have the expected original owner and declaration kind. The distinct recursive axioms are precisely `propext`, `Classical.choice`, and `Quot.sound`.

The audit source uses direct public imports and import-all for all six implementation modules, scans actual module ownership including generated/private declarations, rejects omitted owners/heads, checks closed types and definition bodies, rejects pretty-printer omissions, and recursively checks axioms. The public contract types alone were not treated as sufficient; the actual three definition bodies were also read.

## Mathematical conclusion from the actual types and bodies

The two final signed PreglueComponents theorems derive longitudinal L2 for the literal negative/positive preglue from the original rate suppliers, complete endpoint levels and exact collars. They recover the actual outer endpoint chords of the original native continuation component. No caller-supplied centre-L2 or already-finite-energy premise for the new corrected map remains in the final consumer. The lower PreglueLp proof uses actual exterior derivative agreement, the compact middle and the literal signed translations.

The generic framed theorem retains the supplied frame and tube, positive original weight, actual tube-region state and physical smoothness on the original closed strip. Its conclusion uses the original continuation density of exactly that same map. Compact and Moving discharge the centre/normalization inputs, retaining both signs. The moving statements retain the original plane, two specified sphere factors and entire D-indexed sphere product, the same window and arbitrary original forward direction.

The actual CompactFiniteEnergy and MovingFiniteEnergy definition bodies quantify over the original component strips, gluing length and retained frame, then over the actual state in its region. Their remaining hypotheses are smoothness of that same physical map and its original continuation equation. The conclusion is integrability of `continuationDensity K` for that same map on `openStrip` with volume.

The actual PaperFiniteEnergy body handles all nine original constructors: ordinary, compactPhysical, compactFinal, ordinaryToIncoming, incomingToOrdinary, selectedCompact, ordinaryToSelectedIncoming, selectedIncomingToOrdinary and selectedMoving. Every original member is covered. The first eight specialize the compact property; selectedMoving specializes the full moving property. The actual paperFiniteEnergy theorem derives this property for any supplied retained paper frame family from the original cylindrical-weight package and original geometry. There is no hidden substitution of family, weight, frame, phase, endpoint, physical map or density.

This universal regional property applies directly to the same coherent corrections selected upstream once their same-map region membership, smooth recovery and physical equation are supplied. A separate consumer record would add no mathematical hypothesis discharge. The original three prerequisite node IDs must remain unchanged:

- `continuation-maps--breaking-coherent-corrections`: Open at the checked merge.
- `continuation-maps--breaking-smooth-recovery`: Conditional at the checked merge.
- `continuation-maps--breaking-physical-equation`: Open at the checked merge.

I found no mismatch with the reviewed manuscript conventions or the original finite-energy action. No manuscript amendment is required for this implication. This result does not construct the coherent zeros or prove their remaining recovery prerequisites, uniform energy bounds, convergence, the chain identity, or the complete conjecture.
