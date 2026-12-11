# Independent review of the collar construction of the homotopy topology

Reviewer: `literature_paper`, 11 December 2026. Mathematical baseline:
`87902d293203e075fdf8d377aa7db3c0acc51da7`.

## Decision

**PASS as a mathematical proof-plan reduction** of exactly
`continuation-homotopies--parameter-convergence-topology`, using the full
argument in `homotopy-topology-review.md` and the dependency transfers there.
This is not a claim that a new varying-H Lean compactification wrapper has
compiled. The original topology conclusion is derived from existing generic
topology declarations after physical converse gluing, rather than omitted or
renamed as an unproved premise.

I independently read the original topology contract, its two active direct
consumers, the original extraction/energy/class contracts, the lower-level
`FaceCollars` implementation, arbitrary-map central/end comparison declarations,
the actual relative tube, and the locked mathlib countability/metrization sources.

The seven original topology dependencies must all survive. At the common
topological assembly, the union of **both** original face-construction and
reconstruction chains is necessary. A change that only removes a dependency
edge from each face separately would not implement this proof.

## 1. The native carrier and the identity face are preserved

The construction takes I to be the original fixed-state-index-zero native
solution carrier with `tau >= 0`, in the topology induced by parameter and
compactified map. The added finite carrier F contains exactly composition and
positive-finite-parameter end-breaking configurations. It does not turn the
identity solutions at zero into a new class of added points.

The convenience theorem `FaceCollars.exists_compactification` has a locally-real
hypothesis on all of I, which would be unsuitable at the identity face. The
review correctly uses its component results instead: the topology, native open
embedding, convergence equivalence, first countability, Hausdorffness, sequential
compactness and compactness do not require I to be locally real. Thus the original
native topology at zero remains exact without a new identity-collar adapter.

Native real charts are used only along positive-parameter corrected curves.
For the proper-ray application one can take the open union of the original
native real-coordinate neighborhoods containing those curves. The generic
locally-real-locus result makes that target locally real. Every selected ray
point is an original raw correction and hence has the original index zero;
codrestriction to I is open by the original subspace argument. This does not
assert an unproved global openness or local constancy of an index stratum.

## 2. Escape and exact tails are established before compactification

Composition is injective by its actual tau projection. Its open embedded image
comes from the original native local real coordinates and the generic local
fullness theorem. No topology on the enlarged space is used.

For end breaking, a failure of native compact escape would give a subsequence
converging in the original compactified-map topology while its prescribed
escaping autonomous reading remains nonstationary. The exact declarations
`not_interior_and_negative_reading` and `not_interior_and_positive_reading`
already prohibit this for an arbitrary sequence of continuous maps. They do
not require a fixed source continuation datum, density comparison or energy
budget. This resolves the apparent circularity in the older
compactification-based escape argument.

The full proper-ray contract is essential: each new ray point is the same old
correction, all strict tails agree cofinally, and its pointwise old-time reader
has the stipulated bounded-prefix and divergence properties. Mere properness or
existence of an injective subcurve would not transfer all physical tails. The
topology review keeps this original producer and does not promote its status.

## 3. Reconstruction yields an exact convergence criterion

The old closeness statements may be read before topology as statements about
their same complete physical conjunction: parameter limits, original canonical
component readings, jets, total energy and full relative-class attachment.
Nothing in this change replaces full convergence by local jets alone.

The existing weighted coordinate and regional value-uniqueness statements then
identify each sufficiently late source point with the **same chosen correction**
at its actual physical neck. In the end case phase normalization is eventual,
the central strip is not translated and `sigma = tau - tau0` is unchanged.
This proves membership in every original raw tail; exact proper-ray cofinality
transfers it to every new collar tail.

Conversely, unique collar parameters tending to zero read back to original
physical necks tending to infinity. The original raw forward physical
convergence supplies all energy and class clauses for those same points.
Consequently the `hinr` premise of `FaceCollars.tendsto_iff_conv` is proved before
any boundary neighborhood is asserted. The later topological coverage argument
is a consequence of this criterion.

## 4. Physical uniqueness does not import a fixed-datum theorem illegally

Central and composition uniqueness use the existing arbitrary-map reading
theorem and the actual canonical windows. The comparison components are never
quotiented by translations. Infinite and finite tau limits cannot coincide.

For two end limits, equality of unshifted central readings identifies the same
actual H solution and its full endpoint paths. The original whole-square
comparison to the first exact two-level preglue is then used on the second
escaping window. The adopted relative shear is exactly the identity there for
all target points. Opposite sides therefore make the second window see a
constant chord of the first central component, contradicting nonstationarity.

For the same side, unbounded centre separation would make every bounded window
about the second centre lie in an endpoint tail or in the first midpoint splice.
In that splice both actual inputs approach the same complete matching chord.
At two longitudinal positions witnessing nonstationarity, the preglue-value
distance consequently tends to zero. Whole-square closeness and the second
reading give a positive limiting distance, a contradiction. This explicit
comparison is enough to obtain frequently bounded centre differences.

Only then are `map_eq_shift_of_frequently_bounded_centres`,
`full_chords_eq_of_map_eq_shift` and the quotient equality theorem applied.
Their source is an arbitrary map sequence, so varying H parameters are allowed.
The fixed-D `Native` or `EndAccounting` wrappers are not used. Only the original
autonomous component is identified up to translation. Original class tags agree
because both are eventually equal to the same source class.

This discharges `huniq`; Hausdorffness of the desired space is not assumed to
prove it.

## 5. Both native-interior implications respect the original quantifiers

`parameter-unbroken-convergence` applies only to its retained extraction
subsequence. The review does not use it as an arbitrary-sequence theorem.
For physical-to-native convergence, every subsequence is extracted again.
The given finite parameter and central map determine the central actual
index-zero solution. The original index classification excludes a different
index-minus-one central strip with an extra autonomous component. The original
unbroken-convergence theorem applies on exactly that retained subsubsequence.
A bad native neighborhood subsequence proves the full conclusion.

For native-to-physical convergence, every extracted subsubsequence has the same
finite tau and central map. Arbitrary-map interior/end exclusion removes
nonstationary escaped components. The original extraction, no-loss energy and
complete class theorem then supply all physical clauses on that subsubsequence.
The class theorem has no fixed-class hypothesis: it allows a further subsequence
of any retained matched extraction while preserving its levels. Thus a native
sequence is not silently assumed to have constant class in advance.

The bad-subsequence argument is applied separately to each fixed chart, compact
test set, derivative order, tolerance, energy neighborhood and eventual class
condition. No unproved universal simultaneous extraction is required. This
proves `hinl`, including tau zero, without the enlarged topology.

## 6. The external reuse is exact and already version compatible

The following primary sources were independently retrieved at the project's
locked mathlib tag `v4.36.0`:

| Source | Exact declaration and source location | Git blob |
| --- | --- | --- |
| [ContinuousMap/SecondCountableSpace.lean](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Topology/ContinuousMap/SecondCountableSpace.lean) | `ContinuousMap.instSecondCountableTopology`, line 86 | `0d97ffcd43dc9350c40012def14328cd026ea498` |
| [Topology/Bases.lean](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Topology/Bases.lean) | `TopologicalSpace.secondCountableTopology_of_countable_cover`, line 927 | `c535bd7472c2a2d751f1e28f91282c89ca32c389` |
| [Metrizable/Urysohn.lean](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Topology/Metrizable/Urysohn.lean) | `TopologicalSpace.metrizableSpace_of_t3_secondCountable`, line 128 | `095ef7048e71abfc6ab3dd28f40c0e358f2c2e52` |

The first applies to the compact square and original second-countable ambient,
then to the native product/subspace. The second applies to the finite open cover
by the native image and the existing `closedCollar` images, each homeomorphic to
a second-countable space. Compact Hausdorff regularity supplies T3; the third
then gives the required metrizable topology. First countability and compact
Hausdorffness alone would not have justified metrizability.

No additional dependency version, manifold classification, one-point
compactification or smooth boundary theory is needed. The elementary adapter
work is the explicit finite-cover instantiation and the physical comparisons
above, not a new unproved geometric assumption.

## Integration requirements and accounting

Use the lower-level collar declarations with these proved `hinl`, `hinr`,
`huniq` and extraction premises. Retain all seven original topology suppliers
and both complete face-construction chains. The common downstream consumer must
receive their union after recursively expanding any independently accepted
peer retirements. The paper must place topology construction after physical
converse gluing and remove the earlier unsupported declaration of metrizability.

With these transfers the proposal removes one independent Open action and adds
none. It does not lower the status of any unfinished analytical input or claim
that the final theorem is fully formalized. The original full carrier, native
identity face, actual operators, weighted sources, canonical positions, complete
chords, energy and class conclusions are all preserved.
