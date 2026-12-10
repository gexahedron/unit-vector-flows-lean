> Derived presentation copy of the frozen author review: two displayed-formula punctuation fixes only. Lean source, premises, and acceptance status are unchanged.

# Original continuation first jets and completed state derivatives

**UNCOMPILED SOURCE CANDIDATE. No compiler, production edit, selector change,
controller change, or publication was performed. Source/API review is not
elaboration, kernel validation, exhaustive axiom auditing, or acceptance.**

The three candidate files are:

1. `JainFirst/Pairwise/NativeSelectedContinuationReadoutGeometricJet.lean`;
2. `JainFirst/Pairwise/NativeSelectedContinuationRelativeStateDerivative.lean`;
3. `JainFirst/Pairwise/NativeSelectedContinuationReadoutDerivativeConjugacy.lean`.

They are isolated from the six frozen geometry/constructor files and the
separately frozen completed-equivalence extension. Those earlier candidates
were read but not edited. The new files are outside contribution manifests
and the production module tree.

## Concrete mathematical advance

The package supplies a proposed proof of the genuine full first-jet covariance
for the literal `ContinuationSectionCoefficients` of two retained charts at
the same native continuation solution, followed by the exact derivative
conjugacy for their **original relative completed sections**. No conjugacy,
symbol identity, coefficient derivative bound, or coordinate-transition
estimate is an input premise.

Write the original coordinate fields as ξ and η and the retained finite
readout frame field as M. The four-term symbol in the candidate is exactly

\[
\mathcal L_C(z;j)=j_s+G_a(b_C(z),\xi(z))j_t
  +(D_vG_a(b_C(z),\xi(z))[j_0])(\partial_t\xi(z))
  +D_vF_a(b_C(z),\xi(z))[j_0].
\]

Here a is the same actual Hilbert-family parameter in both charts. The third
term is essential at a displaced state. The product-rule raw jet is

\[
\mathcal J_M(j)=
  (Mj_0,\;Mj_s+(\partial_sM)j_0,\;Mj_t+(\partial_tM)j_0).
\]

`continuationReadout_geometricFirstJet` derives

\[
\mathcal L_{C'}(z;\mathcal J_Mj)=M(z)\mathcal L_C(z;j)
\]

at every point of the open strip and for every raw jet j. Its AE companion
identifies the actual classical coordinate derivatives with the original
weak derivative readers, by the existing weak-derivative uniqueness theorem.

The final proposed result is

\[
D_y\bigl(C'.\mathrm{sectionMap}(\cdot,a)\bigr)\circ e
=t\circ D_x\bigl(C.\mathrm{sectionMap}(\cdot,a)\bigr),
\]

where e and t are exactly the source and target continuous linear equivalences
constructed by the frozen completed-equivalence extension from the same
readouts, states, physical map, and original weight. A short corollary derives
surjectivity equivalence for these two actual state derivatives. It does not
replace either derivative with its chart's original central linearization.

## Why the source-point auxiliary datum is faithful

The reusable production theorem
`SpatialStripTube.shiftedPairFirstJet_intertwines` is stated for ordinary
`StripData`. Its proof only needs residual zero at the single evaluated source
point. The Hamiltonian and almost complex structure are differentiated in
the target/state variable at that point. The actual source derivatives of
the tube, coordinate field, and frame remain in the formula.

For each fixed evaluated point z, `pointFrozenStripData D z` privately packages
the functions H(z,·) and J(z,·), constant in an auxiliary ordinary time. Its
smoothness, tameness, and invariance are inherited from D at that exact z.
The candidate proves the following before invoking the generic theorem:

- the auxiliary physical residual at z equals the actual native continuation
  residual at z;
- its principal tube coefficient at z equals the continuation principal
  coefficient for every fibre displacement;
- its zeroth tube coefficient at z equals the continuation zeroth coefficient
  for every fibre displacement;
- therefore the entire original coefficient germs on the original open fibre
  ball agree, not merely their values at the selected displacement.

The coefficient-germ theorem uses production
`spatialCoefficientFirstJet_eq_shiftedPairFirstJet`, which differentiates the
whole unfactored germ and retains the derivative of the principal coefficient
applied to the current transverse coordinate derivative. Nondegeneracy and a
boundaryless model are explicit, as required by the generic geometric theorem.

No assertion is made that the native solution solves the auxiliary ordinary
equation at any other source point. No ordinary-strip existence theorem is
applied. The auxiliary datum is private proof-local packaging; neither the
original family nor its actual parameter, boundaries, ends, or coordinate
field is replaced. Source derivatives of H or J are not omitted from a state
variation: that variation holds z fixed. The mixed tube derivatives and both
source derivatives of M are present in the reused geometric theorem.

## The relative-section normalization issue is handled explicitly

Production `ContinuationSectionCoefficients.section_eq` identifies the
retained section with a `spatialRelativeSection` based at its original
`C.centreParameter`, here called a₀. It does **not** identify the section with
a plain normalized spatial section at arbitrary current a. Moreover,
`RetainedNativeChart.state_derivative` only records the derivative at state
zero and parameter a₀. Neither fact alone proves the required derivative
formula at the actual displaced x and a.

The second file supplies the missing adapter without assuming that formula.
For every b in the whole original region, it derives

\[
C.\mathrm{sectionMap}(b,a)
=C.\mathrm{sectionMap}(0,a)+S_C^a(b),
\]

where S_C^a is the existing normalized `spatialSection` formed from the exact
retained principal and zeroth coefficients at a. The actual target vector
`C.sectionMap (0,a)` is retained. It can be nonzero when a differs from a₀.

The proof proceeds through existing exact completed-map formulas:

1. `nativeContinuation_centerCoefficient_zero` is invoked with the retained
   `C.centre`, `C.centre_map`, and the literal coefficient record. This derives
   zero of the reference zeroth coefficient at a₀, rather than assuming it.
2. `nativeContinuation_coefficient_freeze` is invoked with the actual family
   and literal zeroth-native identity. The family's exact negative/positive
   collars imply equality with the reference coefficient at every
   displacement in the original tube ball in the frozen tails.
3. `spatialRelativeSection_ae` then gives the literal uncut weighted residual
   on every original completed regional state b. No smooth-core restriction
   is needed in this step.
4. Applying that formula at state zero identifies the actual existing vector
   `C.sectionMap (0,a)` with its weighted zeroth coefficient almost everywhere.
   This gives the precise premise of `spatialOffsetSection_ae`; no extra
   integrability assumption is introduced.
5. `Lp.ext` compares the two formulas and yields equality of the completed
   maps, with the constant restored, on the whole original region.
6. That region is open. The eventual equality at the actual b and the
   derivative of addition by a constant identify the two genuine derivatives.
   Production `spatialSection_fderiv_ae` then gives the complete four-term
   formula for the derivative of the original relative section.

All-displacement freezing is essential here. Freezing only at the chart
centre, or only at the one selected state, would not justify equality on an
open state neighborhood. The production family and native coefficient fields
already provide the stronger fact. The candidate neither narrows the radius
nor changes the longitudinal cutoff from its original value 1.

## Every external premise of the final comparison

| Premise | How it is used |
| --- | --- |
| Finite-dimensional real normed E, A, X, Y | Existing readout construction, compactness, Gram reader, and completion APIs; properness/completeness instances are derived |
| Smooth boundaryless manifold model and metric/charted M | Existing generic geometric first-jet theorem and common manifold chart |
| `form.IsNondegenerate` | Smooth target derivative of the Hamiltonian vector field in that theorem |
| One original `AdmissibleContinuationFamily` and actual Hilbert parameter a | Both literal coefficient records use exactly `family.data a`; reference centre parameters remain separate |
| Same original δ, with `0 ≤ δ` | The final source equivalence and weak/classical derivative identification use the original weight |
| Same lower/upper tracks, branes, input/output maps | The frozen actual fibre maps preserve both original trace assignments |
| One actual smooth embedding incl | Both retained finite readouts and the exact frame comparison use it |
| Literal `ChartReadoutGeometry incl C` and `ChartReadoutGeometry incl C'` | Retained compact features, whole original fibre-ball identities, and vertical injectivity; no chart is reselected |
| Original x and y belong to their smooth cores | Original coordinate smoothness, tube representations, and residual readback |
| Both whole represented maps equal one native continuation solution v at a | Same physical tangent fibre, native residual zero at every evaluated point, exact actual-frame composition |
| `ContinuationStripFullEndJets v δ` for that same v and δ | The frozen readout extension derives physical first-jet, frame, and raw frame-jet bounds |

The second file's arbitrary-state relative-section derivative formula is more
general: it needs only a retained chart and a regional state, with proper E
and feature space Z. It does not need the embedding, a second chart, readout
geometry, finite-dimensional feature assumptions beyond properness, positive
weight, a new native solution at b, or end-jet bounds. It uses the original
chart centre only to prove the reference normalization fact.

No Fredholm, surjectivity, completed conjugacy, multiplier bound, or first-jet
covariance assumption is added. The final surjectivity statement is an iff,
not an assertion that an arbitrary chart is regular.

## Exactly what remains outside this result

This is a comparison of two retained charts of **one whole continuation
component**. It does not identify a local preglue gauge with a component gauge
on a collar. A preglue need not be a zero-centred retained native chart, and
regional physical-map agreement is not the whole-map equality required here.
No uniform operator norm over neck lengths, decaying operator defect,
partition estimate, global parametrix, or one-phase sliced inverse follows
merely from these fixed-pair equivalences.

The exact geometry certificates must still be supplied for the very same
charts used by the regularity witnesses. The stronger compact/moving
constructors and property-preserving selection candidates address that
retention problem, but there is no retrofit for an already chosen weaker
`Classical.choose` witness. The first-jet package does not alter any selector.

This restricted source/API review found a normalization trap in the existing
interfaces, not a contradiction in a paper statement: equality of the
original relative section with its current normalized section requires the
actual constant offset. The candidate keeps that offset. It also keeps the
genuine principal-derivative term at the displaced state. No change to the
paper was made or justified by this review.

## Source review and acceptance boundary

The proof patterns were checked against the actual production definitions,
`StageRegularity/Frame/RelativeFrameJetIdentity`,
`SpatialTubeHamiltonianFirstJet`, `SpatialTubeHamiltonianIntertwining`,
`SpatialTubeCoefficientFirstJet`, `SpatialRelativeSection`,
`SpatialRelativeWeakEquation`, `SpatialStripOffsetEquation`, and
`SpatialStripStateDerivative`. The completed operator argument uses the same
raw-jet AE transport pattern as `SpatialStripFrameConjugacy` and
`FibreGaugeConjugacy`.

Remaining validation includes actual elaboration of the private auxiliary
smooth-family packaging, its coercion simplifications, the offset proof's
completed-zero coercions, and all imported candidate dependencies. Static
checks show no proof placeholders or new axiom commands and imports precede
module documentation. Those observations do not certify Lean syntax or proof
acceptance. The new owned roots and their exact dependencies still need the
normal fresh gate, exhaustive axiom audits, and independent original-contract
and evidence review.
