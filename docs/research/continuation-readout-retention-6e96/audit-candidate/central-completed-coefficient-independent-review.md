# Independent source review: actual central completed coefficients

**Result: PASS for the mathematics and inspected source/API bindings. This is not compiler acceptance.**

Reviewer: witness_geometry, independently reviewing root-authored source. Reviewed on 2026-12-10 at 21:33 UTC. No Lean/Lake command, source edit, workflow activation, cache mutation, or action-status change was performed.

## Exact source

- Commit: 65b595272d922c54809fba2181d529e89ec4dc68.
- Tree: 0347e36ce406fead0dfb71067496d62446cb84fa; direct parent e1cd853632ea8c1f6bd071a836ed0fecdf040af2.
- Path: docs/research/continuation-readout-retention-6e96/central-coefficient-operator-candidate/JainFirst/Pairwise/NativeContinuationPreglueCentralCoefficientOperators.lean.
- Git blob: 870a365820ead0506f38cdaea0b76e5829343781.
- SHA256: 6bcda95e67c2112c399bd09ef5b882a7548cd3cea7e3d8615836838ca9aa153d; 10,240 bytes.
- Public theorem inventory: exists_negative_central_completedCoefficient_covariance and exists_positive_central_completedCoefficient_covariance. There are no private helper theorems. The source also contains the anonymous exponent Fact and three named local ProperSpace instances; an eventual exhaustive audit must include actual declarations rather than guessing compiler-generated counts.

The complete immutable source was read. Its content hash and parent/tree metadata were checked independently. No byte in this implementation was changed.

## Exact prerequisite bindings

The following full source contents were read from immutable repository objects.

| Owner | Immutable origin | Git blob | SHA256 |
| --- | --- | --- | --- |
| NativeRetainedContinuationStateCoefficient | e1cd853632ea8c1f6bd071a836ed0fecdf040af2 | 4ac49186c7e67ccd0b447eab1f2e047e3487d346 | 14f252c5f04bb416c23784ea48166d57eb7f057232a4bca7c23c00378ae84e8e |
| NativeFramedSectionCentreCoefficient | e1cd853632ea8c1f6bd071a836ed0fecdf040af2 | bca6cd8010aeba5f32af71be83a37a5c0181f463 | 1d016ea0cfa1918ccfc1963231cdc807eaad0ed5fa5936f0c7a7c4bcc3fe4066 |
| SpatialCoefficientFirstJetLp | e1cd853632ea8c1f6bd071a836ed0fecdf040af2 | 075f3d361d16a73920fc3c7445b8e7e0b20cf44f | fa6ae2f065fe76ac08965adf260cca066c4aa72d625362b88ed39af3676d7970 |
| NativeContinuationPreglueCentralCoefficientCovariance | 689a61655c8a5a1f27812484b6795832b0bdb5c1 | 14c7a6488ca2b098a95b04085898e49122ba8730 | fdcbfdbe4f07b4da2e49ba8a8114976ded4e771182fdb9547521dc6fc79c08af |
| MovingFrameWeight | exact Git blob fetched directly | 49db7377eb2d11baaa83831d78bcd35b6bf610e5 | d1bf0ef2f5b804f86a3e47fbeb85e6038ecb0f70dec8316fed366895dd5bbce8 |

For MovingFrameWeight, content is pinned by its complete original Git blob, not by an unresolved abbreviated commit or a guessed research path.

Two underlying production APIs were additionally read at 823065e09d10b0251c770b0f399ce9424fd15f50:

- JainFirst/Native/StripAnalysis/StripSmoothWeightSplice.lean: blob 4ee931071076c2054c4aed0f689faf581bc42d43, SHA256 813115e12820c9bf0be5850f2691661a7f8afac186b9ebacd83419a895dad48c.
- JainFirst/Native/BlockF2FibreFieldTransport.lean: blob 3916fd09102fa859c96bc5e5f519f082319a9a7f, SHA256 1c3927e701d025527b8e21616ed8c455a6b06fdae729f19739b0bef98541c02c.

The retained-state owner was also fetched at root's repair commit 58660df2188b0ef69a0ad485ddec3510d3102bff: it is the same blob 4ac49186 and the same complete SHA256 14f252c5 as above. This equality only binds the caller's interface. It does not assert that the repaired state package has passed a compiler or fresh audit.

## Mathematical and quantifier review

For each sign, the original continuation coefficient N is constructed before the universal quantifiers over neck R and admissibility proof hR. It is the actual derivative of the original relative section at the original state x and current family parameter a. The proof does not replace x by zero, identify a with the chart's selection parameter, replace C, or select a different chart after receiving a weak witness.

The supplied ChartReadoutGeometry incl C must belong to this exact C. This is an explicit retained-geometry input, not a theorem enriching an arbitrary earlier weak choice. The application g.atNativeSolution hx w hMap hEnd uses the same original core membership, whole represented component map, and actual component end-jet certificate. The state coefficient is obtained through that certificate and the original strict-radius/coordinate-bound argument.

After R is fixed, W is literally T.frames R hR. Its L coefficient is supplied by the actual FramedSectionAt.exists_centreCoefficient theorem. The original framed section's offset remains present; its derivative is unaffected by the constant. No global preglue equation or zero residual is required to construct L.

Both N and L have the exact longitudinal identity N(z)(0,v,0)=v and L(z)(0,v,0)=v almost everywhere. These are returned, not presumed. Their exact derivative identifications use the original weight δ, original moving planes, and exponent 4.

The raw spatial first-jet expression is a plain function of the three-slot jet. The proof does not silently regard it as a bounded linear operator. Instead, the independently constructed L∞ coefficient representatives identify that plain expression with N(z) and L(z), uniformly over every jet on their respective full-measure sets. ContinuousLinearMap.ext is then legitimately applied to the already constructed linear maps.

In particular, the state representative and the raw covariance theorem use exactly the same transverse derivative:
fderivWithin ℝ (C.tube.fullBoundedValue x) Floer.closedStrip z (0,1).
No conversion to an unproved ordinary derivative or a centre-only derivative is hidden in this caller. The complete four-term coefficient, including the derivative-of-principal contribution at the actual displacement, is retained.

## Both covariance directions and the actual central domains

The argument order and premise types of both original raw-covariance suppliers were checked: T hω g hx hMap hEnd R hR hz hCentral j.

They give, for the actual Fwd and Rev fields:

- L(z) composed with the full jet lift of Fwd equals Fwd(z) composed with N(z).
- N(z) composed with the full jet lift of Rev equals Rev(z) composed with L(z).

The negative region is strictly -(R/2)+1 < z.1; the positive region is strictly z.1 < R/2-1, in both cases only almost everywhere in Floer.openStrip. The raw prerequisite derives the local physical-map germ from the literal central preglue identity and proves the preglue residual zero there from the original off-splice fact. It does not assume a global solution property for the preglue.

The continuation component is not translated: both finite readout expressions use shift 0, the same x, the same T.coefficients, and the literal W. The component's actual PDE and hMap remain explicit inputs through the raw theorem. No ordinary endpoint shift or weighted translation claim enters this central result.

Finite intersections of the full-measure sets for the two representatives, two weight identities, and open-strip membership are sufficient. For each fixed R, the result is almost everywhere in z; no unjustified exchange to a single R-uniform exceptional set occurs.

## Variable-frame smooth-weight cancellation

The production jet lift is

J(G)(j) = (G j0, G js + (partial_s G) j0, G jt + (partial_t G) j0).

Thus its value projection is G applied to the original value projection, while both frame derivatives remain in the other slots. The production smooth-weight symbol is A(z) minus the original logarithmic weight slope times the value projection.

MovingFrameWeight proves the exact defect identity for arbitrary G. At the same coordinate z and the same δ, the two scalar slopes agree, so their difference cancels. Consequently the two zero raw defects above give the two stated smooth-weight coefficient identities. This cancellation does not require G to be constant, close to the identity, or globally invertible.

The checked almost-everywhere interfaces and composition orientations match the new caller exactly. The proof retains both Fwd and Rev derivatives in stripFibreJetField. No estimate, smallness, inverse, or desired coefficient identity is added as a hypothesis.

## Hypotheses and limits

The theorem explicitly keeps finite-dimensional E, ambient space, and both feature spaces, the boundaryless model, original nondegenerate form, nonnegative original δ, original family/current a, original branes/endpoints, same C/x, same T, core membership, map identity, and original continuation end jets. C and x are declaration-local binders. The substantive hypotheses used in proofs are explicit theorem binders; the earlier section-variable omission pattern is not repeated here.

This result supplies actual bounded coefficients and their local, almost-everywhere moving-frame identities. It does not by itself construct cutoff StripFibreMaps, prove boundary-plane maps, give a uniform-in-R norm bound for L, prove completed cutoff commutator bounds, attach an index/phase certificate, or construct a right inverse. Those are separate applications.

No concrete mathematical or source/API mismatch was found in these two caller proofs. Their research prerequisites still require their own accepted compiler/fresh-audit chain. This report does not upgrade source-reviewed dependencies to accepted production, assert a full import-closure build, close action #213, or claim a manuscript correction is necessary.

