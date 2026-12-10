# Review of the pending original-packet consumer

Date: 10 December 2026. Reviewer: `/root/coordination`, independent of the author of [PacketInterop.lean](PacketInterop.lean).

**Status: source review only; uncompiled research.** This draft is outside the active implementation manifest and the five-origin audit. The review does not give it compiler acceptance or change the original action's Open status.

## Producer and exact witness retention

The reviewed producer is `exists_finiteH_originalJointRelativeIndex_of_originalPacketWeight` in [PR #168, exact commit `62078c2465040950d86876bb9da27bb90f6c407e`](https://github.com/gexahedron/unit-vector-flows-lean/blob/62078c2465040950d86876bb9da27bb90f6c407e/JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHJointRelativeIndexInterop.lean). That source states its separate coefficient dependency on PR #173 at `02600358a0e7149dc36b6a763656b37e99a7486b`. Neither peer source is claimed to have final compiler/audit acceptance here.

The consumer invokes the paired producer exactly once, with constant `Bool`-indexed copies of the given two comparison families, their selected parameters, the neck, the relative parameter and the actual native strip. The producer's two inputs therefore have the same literal full endpoint paths and physical datum.

The consumer retains the false-index tuple:

- The boundary planes, physical tube `S`, frozen section `Ψ` and physical-readout witness `C`.
- The exact `Gcoef`, `Fcoef` and their smoothness proofs.
- Every field of `hPhysical false`: central physical map, complete endpoint readbacks, displaced lower/upper boundary membership, displaced boundary tangent identifications, smoothness and zero of the frozen section, its native jet derivative, and its weighted physical residual.
- Every field of `hJoint false`: native principal and zeroth coefficient readouts and joint-section smoothness.
- Every field of `hSlices false`: equality of the frozen slice on the full original state region, the joint zero at the centre, and both equalities identifying its actual state derivative with `L` and the original frozen derivative.
- The producer's exact `hFredFalse : (L false).IsFredholm`.

The witness `C false` retains all its structure fields, including its original background, coefficient domain, smooth physical readout, feature and clock data. The final surjectivity application consumes precisely these witnesses. The unused true-index Fredholm and relative-index conclusions are discarded; they are not replaced with assertions about an unrelated chart.

No additional `hFred` premise appears in the consumer. Its same-state Fredholm evidence comes from the original packet producer, after that producer has identified the actual joint section and state derivative. There is no independent existential chart equality, target substitution, fresh weight choice or new relative-parameter selection in this composition.

## Scope and domain conditions

The following conditions are genuine parts of the draft's domain and must remain visible in any integration claim.

| Condition | Effect |
| --- | --- |
| Product reference structure and `manuscriptUpper` | This is the manuscript's concrete cylindrical specialization, not the more general arbitrary-reference-structure statement available in the active conditional theorem. |
| `OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ` | The consumer retains the existing selected packet and its richer common-weight contract. It does not derive this contract from an arbitrary inequality `δ > 0`. |
| `edge ∉ s` | Covers every required proper stage, including the empty stage. There is no separate nonempty-stage assumption. |
| `0 < T` | Covers the positive-neck interior only. The identity face and broken faces are not included. |
| Original opposite comparison families and their original members | No regularity selection or independent replacement family occurs. The arbitrary relative parameter `c` remains unchanged. |
| Full `HamiltonianChord` endpoints on the starting lower graph | Both complete chord paths remain in the native strip type and in every produced map's endpoint readback. |
| Original local neck neighborhood | The coefficient readouts are physical on `movingNeckNeighborhood T`; the smooth coefficient extension outside this neighborhood is not asserted to represent the original physical equation there. |
| Same open state region and dense smooth core | The frozen-section equality holds on the original full region, while its native residual and tangent formulas are retained on their stated core domains. The consumer does not shrink or silently identify another chart domain. |

The common-weight hypothesis is an existing packet property. Its definition in [NativeCylindricalCommonWeightPicker.lean](../../../../JainFirst/Pairwise/NativeCylindricalCommonWeightPicker.lean) includes endpoint spectral/rate conditions, the full certified-product-frame assertion at that same weight, and the original ordinary continuation data. The corresponding cap and original packet selectors already formulate these conditions before making the packet choice. Integration must thread the retained packet instance; it must not choose a smaller weight after the original section or counts have been fixed.

The theorem proves surjectivity at the centre of the produced local joint section for an arbitrary given native solution. Applying it at every native solution supplies local centred statements. It does not itself construct a native chart cover or a single global coordinate chart over all necks and solutions.

## Does parameter-sections require a separately fixed chart?

The current `continuation-analysis--parameter-sections` record in [milestones.json](../../../../blueprint/milestones.json) is a construction of the jointly smooth original physical residual, retaining local native zero correspondence and the original frames/completion. It does not name a separately fixed universal arbitrary chart `C` to which every construction must be equal. The underlying data, weight, physical family and later-retained chart must nevertheless stay the same throughout their consumers.

This permits a coordinated construction in which the packet producer's tuple is chosen **once**, that exact `S/C/Gcoef/Fcoef/Σ` is used as the parameter-sections chart, and native-to-weighted coverage and weighted-to-native recovery are proved for that same tuple. The surjectivity consumer can then use its exact state operator without a new comparison theorem.

There is a different obligation if parameter-sections has already retained another chart. The existence of the packet-produced tuple does not identify it with that chart. One must then prove same-tube equality of the residuals and derivatives, or a suitable smooth invertible source/target coordinate transfer, preserving the literal neck and relative parameters. Equality of zero sets or independent existence of both charts is insufficient.

In this draft `C : FiniteHJointPhysicalReadout S T` is a physical-readout witness. It is not, by itself, the full native zero-chart homeomorphism required by parameter-sections and chart-cover. Although the draft supplies the physical tube, finite coefficients, smooth joint residual and onto derivative, the native recovery and topology must still be attached to these same witnesses. That is the correct cross-lane integration boundary.

## Review outcome

No mathematical defect was found in the single-producer, false-index composition. It eliminates the explicit actual-state Fredholm hypothesis of the active conditional application at the level of the proposed original-packet theorem. Acceptance still requires the exact peer producer and its coefficient dependencies, fresh compiler checks, exhaustive actual-origin/type/axiom evidence, and a shared-witness connection to the separately owned native chart construction. No manuscript modification follows from this source-level composition review.
