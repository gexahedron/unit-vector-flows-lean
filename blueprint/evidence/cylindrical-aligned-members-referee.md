# Referee: actual cylindrical end-family members

**Date:** 5 December 2026. **Lane:** `5fb234`.

**Review status:** independent source and mathematical contract review of the
additive generalized-cylinder package, including checkpoint
`ebbcdd119d2504f2863ef5280e119f2cc68b2083` and the preserved upstream progress
through `9f0c7f2`. This report does **not** certify a
completed Lean build or a passed recursive axiom audit. Those receipts must
be checked on the final source snapshot before any blueprint promotion.

## Result and retained objects

The reviewed construction addresses the consult-023 scope gap: its ends are
the literal final frames of every member of the retained isolated-end family
`Q`, rather than only the original Cayley seed. I found no mathematical
mismatch with the R45 cone argument requiring a manuscript change.

The common assumptions are the existing finite graph and incidence data,
`0 < R < 1 / 8`, the chosen reference and upper structures, the retained height
`a`, the retained collar `U`, the supplied `Q` with `EndMembers`, and the test
window. Chord protection and the Fredholm attachment additionally use the
same `EndCollar` witness for `U`. These are upstream inputs; they are not
newly selected in this package. The package does not select a regular end
parameter, a regular cylindrical parameter, or a weight.

The concrete data are
`retainedData hQ W p s b = (retainedFamily hQ W p s).data b`.
The family is retained once for each `p,s`. Every consumer uses that same
definition. Its dependence on `p` is not asserted to be smooth; the ordinary
Fredholm engine permits an arbitrary parameter type and is applied to
`HilbertParameters × HilbertParameters`. Smooth variation within one
cylindrical family is supplied by its existing Hilbert-family construction.

There are two window names in the concrete application. The argument `W`
is the initial test window, and `WB := bufferedWindow W` is the window on
which `retainedFamily` is built. The precise concrete confinement rectangle
is `commonWindow WB`, with radii `WB.C + 2` and `WB.H`. The generic theorems
state radii `W.C + 2` and `W.H` for **their family's window**. In terms of the
initial unbuffered window the concrete radii are `W.C + 3` and `W.H + 1`.
Buffering precedes the choice of profiles and families.

This exposed a genuine **blueprint bound/notation error**: consult 023
constructs the retained families over the buffered window, while the
`cylindrical-window` sentence still printed the raw initial `W.C + 2,W.H`.
The required metadata repair is to state `commonWindow WB`, explicitly
defining `WB := bufferedWindow W`, and to name the same rectangle in the
`cylindrical-window--complex-structure` assumptions. This is not a silent
renaming of the input window. The generic `end-bounds` and `boundary-tails`
actions require no change; they are instantiated at `WB`. The manuscript
requires one sufficiently enlarged common rectangle and has no conflicting
numerical bound.

## Exact thirteen-action contract mapping

Names below use the following namespace abbreviations:

- `CM` = `JainFirst.Unconditional.CylindricalAlignedMembers`.
- `AA` = `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily`.
- `AL` = `JainFirst.Pairwise.NativeCylindricalAligned`.

The table records source coverage, subject to successful final strict
builds and audits. It is not a request to promote additional actions.

| Claimed action | Contract checked | Exact source declarations and attachment |
| --- | --- | --- |
| `cylindrical-test-curves--aligned-reference-cylinder` | For every `p,s`, construct the cylinder from the three literal final frames of `Q.data p (endIndex edge s k)`, with one lower structure independent of `p,k`, the prescribed upper slices, the original zero-parameter cylinder, and one retained admissible family over the buffered window. | `CM.references`, `memberHeight_eq`, `memberFinal_eq`, `memberFinal_lower`, `memberFinal_upper`, `memberCompactEnds_eq`, `memberCylinder`, `memberCylinder_zero`, `memberFamily`, `retainedFamily` in `Construction.lean`; `AL.originalLower_eq` and the seed equalities justify the common lower and unchanged seed. |
| `cylindrical-test-curves--perturbation-end-readback` | For every `p,s,b,k,t`, product splitting on an **open neighbourhood** of the whole selected end fibre, read back to the same full-dart final frame of `Q`. | `CM.retainedData_original_end_neighborhood` in `Readback.lean`, using `AA.at_end_neighborhood`, `memberCompactEnds_eq` and `compactData_intertwines`. Existing `selectedEndNeighborhood_isOpen` and `selectedEndPoint_mem_neighborhood` prove openness and containment. `retainedData_original_end` is the exact-fibre specialization. |
| `cylindrical-test-curves--perturbation-lower-readback` | At time zero on every point of the complete affine moving lower family, retain the planar factor `i` and the one full-dart lower structure independent of both parameters. | `CM.retainedData_moving_lower` in `Readback.lean`, including **both** the planar-component equality and assembly-derivative intertwining with `originalLower hRef upper hUpper a`. |
| `cylindrical-window` | One rectangle confines every full ordinary strip for both test graphs and every intervening graph, and every moving-test-curve continuation formed within the same cylindrical family. | `AA.strip_mem_commonWindow`, `outgoing_strip_mem_commonWindow`, `incoming_strip_mem_commonWindow`, `moving_mem_commonWindow` in `NativeCylindricalAlignedWindow.lean`; `domainContinuation_mem_commonWindow` and `joiningContinuation_mem_commonWindow` in `NativeCylindricalAlignedWindowContinuation.lean`. Instantiate `F := retainedFamily hQ W p s`. `CM.retainedData_strip_mem_commonWindow` gives the explicit ordinary-member application. The rectangle is `commonWindow WB` as explained above. |
| `cylindrical-window--complex-structure` | Outside that rectangle, projection intertwines every member's complex structure, and that of every continuation formed within this family, with `i`. | `AA.window_exterior_J` and `AA.domainContinuation_exterior_J`, on the exact complement of `commonWindow`, instantiated at the same retained family and buffered window. No end-readback certificate is assumed. |
| `cylindrical-window--hamiltonian` | All members and within-family continuations have zero Hamiltonian, so the Hamiltonian vector field and its planar projection vanish. | `CM.retainedData_hamiltonian_zero`; `AA.hamiltonian_zero`, `projection_H`, `domainContinuation_hamiltonian_zero`, `domainContinuation_projection_H`. The full vector-field conclusion is the existing `SmoothTwoForm.hamiltonianVectorField_const` applied to the proved zero Hamiltonian. |
| `cylindrical-test-curves--member-frozen-neighbourhoods` | The **defined** `K(s)` is closed, fixed before `p,b`, and every member agrees with the same original cylinder outside it. | `CM.compactVariation`, `frozenSet`, `frozenSet_isClosed`, `retainedData_frozen`, `retainedData_frozen_seed` in `Frozen.lean`. `compactVariation_eq` in `Protection.lean` identifies the very same variation locus with the literal final-frame locus. |
| `cylindrical-test-curves--member-chord-protection` | The same `K(s)` misses every point of every complete outgoing chord, and every proper-stage incoming chord, for every `p,b` and transverse time in `[0,1]`. | `CM.outgoingChord_not_mem_frozenSet` and `incomingChord_not_mem_frozenSet` in `Protection.lean`, specialized to `retainedData` and `retainedData_hamiltonian_zero`. These results are stronger in transverse time: all real times are allowed. The four `EndSupport*` implementations establish protection of the exact end-variation closure from the retained collar. |
| `cylindrical-test-curves--member-chords-finite` | Every member has finite complete outgoing and proper-stage incoming chord carriers on the original labels, at the retained height. | `CM.retainedData_outgoing_chords_finite` and `retainedData_incoming_chords_finite` in `Chords.lean`. Finiteness is read directly from the zero-parameter conjunct of `hQ` by a private helper in `Chords.lean`, then transported by `NativeCylindricalAlignedChords.seed_chords_finite_iff`, which is identity on complete paths. This source depends on `Construction`, not the Fredholm package. No strip-finiteness premise is introduced. |
| `end-blocks--constant-boundary-interval` | Every incoming strip with equal planar end coordinates has constant **projected** lower boundary. | `CM.retainedData_incoming_lower_constant` in `Geometry.lean`, an actual-member instantiation of `NativeCylindricalAlignedEnds.incoming_lower_constant`. The statement is about the planar lower side, as in the manuscript argument. |
| `end-blocks--constant-projection` | Every outgoing strip, and every equal-end incoming strip, has constant planar projection on the entire compactified source. | `CM.retainedData_incoming_constant_projection`, `retainedData_outgoing_constant_projection`, `retainedData_outgoing_projection_eq_crossing` in `Geometry.lean`. The outgoing value is the same unique test-curve crossing. |
| `end-blocks--triangular-order` | At every proper stage there is no incoming strip with negative end over the torus crossing and positive end over the antidiagonal crossing. | `CM.retainedData_incoming_forbidden_empty` in `Geometry.lean`. Its conclusion holds whenever those actual endpoint conditions hold, hence in particular at every proper stage. Native `output` is the negative longitudinal end and `input` the positive end; the proof preserves this order. |
| `cylindrical-test-curves--all-strip-fredholm` | For each required stage/profile, one positive window precedes **both parameters and every full-carrier strip** and provides the native frame, tube, reference section/Fredholm derivative, all small nonnegative weighted sections with the same symbol/index, and the physical translation slice for nonstationary strips. | `CM.joint_outgoing_window`, `joint_incoming_window` in `Fredholm.lean`, with the precise `JointCountWindow` in `FredholmStatements.lean`; `FredholmSections.lean` instantiates `exists_mixedStageCobordismRelativeFamilyUniformStripFamilies` with `(p,b)`, baseline `A(0,s)`, exact `frozenSet`, retained label complements, and a finite covering carrier of the seed's complete chord paths. |

## Checks of the construction and frozen set

The potentially dangerous replacement of an actual end path by a new
height equation is resolved by a literal equality:
`memberHeight_eq` uses `Q.sameHamiltonian` and equality of the complete
complex-structure family. `memberFinal_eq` is proved from this equality
before the final frames enter the cylinder. The common lower comparison
uses the common time-zero slice and the same Hamiltonian flow, including
across distinct end-family parameters. The prescribed upper structure is
read at time one. The seed equalities preserve the original definitions.

The support argument uses `Q.frozen` and `Q.sameHamiltonian` directly. After
the actual final-frame change of coordinates, every end member is fixed
on one open transported collar, independent of the parameter and end
index. Its complement therefore contains the closure of the variation
locus. Actual full end chords lie in that collar by `EndCollar` and the
Hamiltonian flow identity. The coordinate argument sends the **exact**
compact variation closure into the full-dart closure and proves protection
for that same compact closure. It does not replace the required set by an
unrelated existential support.

`frozenSet` is exactly the union of the closure of the buffered free region
and the preimage of that compact variation closure. Both parts are proved
to avoid the whole original chord paths. The interpolation-congruence
theorem proves equality with the same zero cylinder outside this union.
The set is closed; its compact-factor end support is compact. No assertion
that the full cylindrical `K(s)` is compact is needed.

For Fredholm attachment, endpoint nondegeneracy and seed chord finiteness
are read from the supplied `EndMembers` at zero. The actual lower/upper
embeddings and their tangent complements use the same height and graph
labels. No end spectral gap is an input of the ordinary Fredholm window.
The engine produces one window for the product parameter type, rather than
separate windows after fixing `p`. The complete incoming carrier, including
cross-component strips, is retained.

## Manuscript review and corrected scope issues

The reviewed manuscript is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, R45, Git blob
`3602589b5ccbf49c104ea5eee3cb5025379ca952`.
The cone proof around lines 1166–1222 fixes one transported lower structure,
the independently prescribed upper end structures, the triangular end
order, equal-end rigidity, and the corresponding actual end equation.
Those requirements are compatible with this construction. The earlier
seed-only scope did not establish the needed assertions for every retained
`Q(p)`; that was a formalization scope gap, not evidence that the paper's
argument needed alteration.

The first review found two narrower draft statements. The end readback was
initially only on the selected fibre; it now holds on the named open
neighbourhood. The moving-lower readback initially stated only the compact
assembly-derivative equation; it now also states the planar `i` component.
Both issues have been addressed in the reviewed source. Compilation remains
the separate pending gate.

A second blueprint wording correction is needed for
`end-blocks--constant-boundary-interval`. Its sentence said that the incoming
strip “has constant lower boundary,” whereas both the manuscript and the
Lean theorem assert that the **planar projection along the entire lower
boundary** is constant. The remaining compact-coordinate lower side of a
nonconstant end strip need not be constant. The repaired sentence is “has
constant planar projection along its entire lower boundary,” retaining the
same action, dependencies and layout. This makes the formal statement
match R45's explicit “the projected lower boundary is constant”; the
manuscript itself needs no change.

## Boundaries of this review and package

The finite minimum `joint_count_cap` / `joint_selection_cap` covers ordinary
cylindrical Fredholm windows. It does **not** alone establish
`cylindrical-test-curves--end-family-weight-cap`, whose contract also includes
the retained end spectral bounds, continuation cap and false-end cap.
There is no new weight selection or shrinking of an already retained weight.

The generalized `NativeCylindricalAlignedEndCounts` supplies compact
final-frame chord/strip/moduli/isolated-carrier identifications and weighted
counts by restriction of the same weighting. It does not complete the
full-dart height-data coefficient normalizations, independent-data
continuation comparison, geometric compactification, collars or final
chain-level identities.

No regular end tuple or cylindrical parameter is selected by this package.
Upstream main through `5bd8a1e` now records the generic
`cylindrical-test-curves--same-fibre-split` and
`cylindrical-test-curves--end-frame-transport` as proved, with the member
correspondence and conditional member transfer in the preserved 28-source
diagonal package. `cylindrical-test-curves--end-data-regularity` is also
proved upstream in universal form for every weight satisfying its two end
weight properties. These advances must not be described as unconstructed.

Attaching that diagonal transfer to these particular retained families and
their literal baselines, then carrying out the final retained-weight and
regular-parameter assembly, is outside the present thirteen-action claim.
Diagonal regularity, stationary regularity and the off-diagonal regularity
selections remain separate consumer actions. Likewise, the within-family
continuation confinement above does not construct the independently selected
comparison data, their analytic Fredholm packages, or the moving-boundary
and homotopy comparison moduli. The concurrently integrated base physical
Hamiltonian forcing and proper-stage quotient coverage are preserved
upstream contributions and receive no credit from this package.

Existing Quadradot, Claude and Antigravity implementations are consumers or
preserved upstream sources, not modified implementations in this additive
lane. In particular this package does not claim Claude's `.ofEndFamily`,
image-end residual regularity or diagonal split-transfer work, or
Antigravity's continuation-analysis work.

## Handoff to the retained member diagonal transfer

The next consumer can use the existing
`JainFirst.Unconditional.CylindricalRegularity.Diagonal.endsDiagonalTransfer_of_fredholm_correspondence`
in `Diagonal/Main.lean` for **these retained families**, with
`Λ := HilbertParameters` and `ends := Q.data`. No edit to the owned diagonal
implementation is required for the following downstream adapter:

1. Prove the literal baseline equality between `CM.memberCylinder hQ WB p s`
   and `Diagonal.memberSharedData edge hRef upper hUpper a Q p s`.
   `CM.memberCompactEnds_eq` gives precisely its `endsCompactData` argument;
   `AL.actualCompactLower_eq` with the seed bundle gives its fixed seed lower
   structure. Transport `CM.retainedFamily hQ W p s` along this equality and
   prove that its `.data b` is exactly `CM.retainedData hQ W p s b`. This
   transport must preserve the chosen family rather than select another.
2. Produce `Diagonal.EndsJointFredholm` for this transported family. Its
   `ProductFrameFredholmAt` conclusion quantifies over **every certified
   frame**. `CM.JointCountWindow` retains a selected full native package and
   does not itself state that stronger quantifier. The same raw theorem
   `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`,
   with the same product parameter, `frozenSet`, seed baseline, labels and
   chord cover, supplies the needed every-frame output. The output reduction
   is already illustrated by `Diagonal.Fredholm.family_productFrameFredholm`
   in `Diagonal/Fredholm/Generic.lean`. Combine the resulting stage windows
   using `Diagonal.Fredholm.endsJointFredholm_of_stageWindows` in
   `Diagonal/Fredholm/Seed.lean`.
3. Supply the correspondence directly by
   `Diagonal.Correspondence.endsCorrespondence_of_hamiltonian` in
   `Diagonal/Correspondence/Main.lean`, using `Q.sameHamiltonian`. Then apply
   `endsDiagonalTransfer_of_fredholm_correspondence`. Its planar-gap minimum
   is already part of the proved assembly.

The upstream `same-fibre-split` assumption note must preserve this
distinction: the now supplied selected native-package window does not itself
state `ProductFrameFredholmAt` for every certified frame. Clarifying that
consumer note changes no theorem, mathematical premise, status or dependency.
It is separate from the two blueprint statement corrections above and does
not promote the remaining diagonal-transfer action.

This is the per-retained-family route. The broader
`memberDiagonalTransfer_of_jointFredholm` accepts `MemberJointFredholm`,
which universally quantifies over every admissible family over the member
baselines; the presently chosen-family theorem must not be presented as
that stronger universal package. Neither adapter nor the resulting retained
transfer is claimed or implemented by this thirteen-action review.
