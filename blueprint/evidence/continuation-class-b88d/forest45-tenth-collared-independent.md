# Independent review: ActualCollaredForestClassTransfer dependent-binder repair

**PASS for the bounded source repair.** Candidate `664667e724736b88041fa9ceaab43bdef6ab57c3` faithfully replaces executed `37325955c7c6b12248d62dc8d831564965c86adb`. Normal/fresh compilation and compiled-contract acceptance remain pending.

Machine binding: `8400a83ada0a3f7c6dc51a74df8e0b261045a10f`. Owner receipt: `4090dcb0adaa95945b6084a7f6ed92e8841d3246`.

## Exact evidence and cause

I read the complete old source, complete candidate change in context, the full owner receipt and the complete actual owner diagnostic block 2421–2504 in packet `a13f0d6e2877d18acd6de9267cb8582961a3e70d`. It belongs to actual source `8bac776966062831ee3ad04f869807f1d99c05c0`, run 48823701584 / job 150119124322, attempt 1. The canonical raw manifest is `ef94f241f85f9b3082a665b6c8ae05cafd8deeb6`; raw SHA256 is `ae246ab618a34ea670c7a7ff6cccf4ffbcdb1758c1d62cb6e3e7730e0924221f`.

The primary errors report hygienic edge/G/hRef/upper/hUpper/a/hR/s names while elaborating the dependent variable command at old lines 67–87. The separate warning at line 58 identifies one automatically included, unused Fact instance in the private subset helper. The two missing public names in the final axiom-print commands follow those failed declarations; this review does not infer any further emitted body error.

## Faithful repair

The eight substitution patterns expand thirteen uses of Form, Target, Track/Support and High only inside the dependent variable block. Their replacements are literally the existing notation right-hand sides with the same current parameters:

- The continuation form remains the edge form for the same RemainingDart edge.
- The target remains CylindricalTarget edge.
- Each lower graph remains cobordismFixedBoundaryLower of the same profile over the same compactSupport/originalMovedLower data.
- The upper label remains the support of the same upperBrane edge hR s.

Consequently the original sequence, level strips, frozen-node payload tuple, maps, forest, profiles and clocks are not replaced. Parameter-independent CI remains unchanged.

The added scoped omit applies only to forestTransferLowerSubset and removes precisely the unused Fact instance named by the actual warning. Its written header and proof remain byte-identical; the surrounding public section instance remains declared. No linter is disabled.

## Preserved contracts and mechanical binding

The complete forward substitution reconstructs the candidate exactly; the complete inverse reconstructs the old file exactly. Python hashlib independently recomputed both Git blob identities, SHA256 values and UTF-8 sizes. The candidate is 12,680 UTF-8 bytes and 229 source lines, SHA256 `8e43db74a72ad1b3926d6b6431a9b13867a112cf8b3f7480de6c56e30bdbffea`.

Both complete public source headers retain the exact I9 canonical hashes:

- actual_collared_forest_conservation_iff_coefficient: `f01bc839ff6428b5dd6af03ff19a6b45aea3bad438fe41377aaf4a8f1c29556c`, line 102 → 107.
- eventually_actual_collared_forest_conservation_of_coefficient: `3def70f0fbe4e0cd93ece666feaf6c50e27c8f98d98da49c1bd7ca1c7e30ef04`, line 194 → 199.

The entire include/public-statement/proof/axiom-print tail is byte-identical, as are imports, modes, options and notation definitions. Both full exterior path and clock identities, matching levels, original nodes and unchanged caller selector remain explicit. There are no material definitions in this owner. No new hypothesis, desired conservation premise, selector, weaker equality, heartbeat change or assertion of compiled acceptance is introduced.

This receipt approves only the exact source repair and its metadata rebinding. The original conservation action remains Open. No source, ref, workflow, blueprint status, expanded inventory, fixture suite or import graph was modified by this independent review.
