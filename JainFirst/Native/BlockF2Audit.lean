module

public import JainFirst.Native.BlockF2Boundary
public import JainFirst.Native.BlockF2Branes
public import JainFirst.Native.BlockF2Coupling
public import JainFirst.Native.BlockF2CommonDecay
public import JainFirst.Native.BlockF2Decay
public import JainFirst.Native.BlockF2EndsCompletion
public import JainFirst.Native.BlockF2Morrey
public import JainFirst.Native.BlockF2Nontrivial
public import JainFirst.Native.BlockF2Operator
public import JainFirst.Native.BlockF2RegularityObstruction
public import JainFirst.Native.BlockF2Representative
public import JainFirst.Native.BlockF2Sobolev
public import JainFirst.Native.BlockF2Spectral
public import JainFirst.Native.BlockF2Trace
public import JainFirst.Native.BlockF2TraceBound
public import JainFirst.Native.BlockF2Translation
public import JainFirst.Native.BlockF2WeightedValues

/-!
# SLF2: actual block source, V2 endpoint realization, and obstruction ledger

This audit targets `NativeInterface.V2.VertexBlockStripSliceAcceptance`.
It does not prove that milestone, `PairRegularityAcceptance`, or `mu1_sq_eq`.
The declarations below retain the literal fixed `stripData`, actual brane
presentations and the growing raw norm `exp (δ |s|) (ξ, ξ_s, ξ_t)`.
No interface, predecessor file, root import, dependency or toolchain was changed.

## Source contracts and adaptation

P0: Robbin--Salamon, *Asymptotic behaviour of holomorphic strips*, 40-page local
PDF, Theorem A on PDF pages 4--5 and Theorem B on PDF page 5; Schmaeschke,
arXiv:1606.05327v1, PDF page 49. The hypotheses are smooth totally real transverse
ends, finite energy, and the compatible symplectic form (Hypothesis H).
The actual compact branes, identity flow, tangent images, and one spectral gap
for all four chords are proved here in V2 terms. SLC2's closed-strip equation and
metric energy comparison discharge the analytic hypotheses of the integrated
C¹ decay theorem. Its conclusion includes the sides. `BlockF2CommonDecay` chooses one actual
Darboux chart and one positive spectral interval per corner before quantifying
over native strips. Constants and cutoffs can depend on the strip. All-orders
bounds in every permitted chart and comparison with one chosen weight remain open.

L1: Oh II, 471-page local PDF, pages 136--138, and the source-contract compact-core
Sobolev material. Here the actual completion has genuine weak derivatives,
injective values, bounded side traces with full smooth-witness agreement,
curved boundary constraints, continuous representatives satisfying every
pointwise boundary constraint, continuous values vanishing at infinity, interior
compact core sections proving nontriviality, and pointwise growing-weight control.
The two-ended norm is used literally. No one-sided end completion is identified
with it without a proved map. Global pullback frames, boundary-preserving
nonlinear charts, chart transitions, coverage, smooth CR sections and bootstrap
of their weak zeros remain separate.

L2/L5/L6: Robbin--Salamon, *The spectral flow and the Maslov index*, 33-page local
PDF, conditions CR-1--CR-3 on page 27, Theorem 7.42 on page 28, Remarks 7.45/7.47
on pages 31/32; Schmaeschke PDF pages 51--58. These require actual asymptotic
boundary conditions and coefficient limits. Their W¹,² model is not the literal
V2 growing W¹,⁴ source. The actual constant-corner CR coefficient has been
extended boundedly on that source with its exact smooth formula. Neither a
bounded end inverse nor Fredholmness follows merely from this construction.
A normalized translation slice has genuine codimension one and its Fredholm
index drops by one, conditional on the displayed full operator being Fredholm
and killing the given orbit. Full index one/two gives sliced kernel dimension
zero/one when full surjectivity is also supplied. No Viterbo or capping
normalization of a native strip has been assumed or asserted.
`PairIndexParityAcceptance stripData (lowerBrane 1) upperBrane 4 δ degree`
is not supplied: comparison with the actual full native derivative remains open.

R1/R2: Schmaeschke PDF pages 59, 62--64 and 65--69 concern a permitted universal
variation and a regular choice, not automatic regularity of this fixed datum.
Evans--Lekili arXiv:1401.4073, Lemma 3.3.1, PDF pages 7--8, is a one-label disc
statement. The actual trine tangent projects onto each full two-dimensional
sphere tangent, and each projection fails total reality. Thus the proposed
factorwise rank-one automatic-regularity hypotheses fail. Explicit rank-three
Fredholm models of index one and two with a -2 partial index are proved
non-surjective. They are obstruction examples for an index-only argument, not
counterexamples asserted for actual native block strips.

Oh's 1993 Part I, local 45-page PDF, Theorem 1.1 on PDF pages 2--3 assumes
minimal Maslov numbers at least three. It does not supply this Maslov-two
mixed-strip classification. Additional primary-source searches consulted
arXiv:1703.05343v3 (44 pages, self-Floer theory of homogeneous Lagrangians) and
arXiv:1510.08031v3 (73 pages, Platonic disc analysis); no mixed-strip
classification for the fixed block pair was identified there.
Local PDF hashes and page receipts are in
`.lake/scratch_SLF2/source_receipts.json`.

## Precisely open premises

* In `strip_translation_jet_ne_zero` and `exists_strip_translation_slice`,
  `orbit` must belong to the actual V2 completion and `hreal` must identify
  it almost everywhere with the weighted jet of the framed geometric ∂s u.
  Membership, its derivative slots, and that realization are open for
  arbitrary nonstationary native strips.
  V2 also shares one chart orbit over its entire zero locus; the one-strip
  normalization proved here does not establish that stronger realization.
* In the sliced-operator acceptances, `hnorm : slice orbit = 1`,
  `horbit : fixed orbit = 0`, `hfred : fixed.IsFredholm`, and where used
  `honto : Surjective fixed`, `hindex : fixed.index = 1` or `= 2`
  are explicit. Normalization is available once the preceding geometric orbit
  realization is supplied. Killing the orbit, Fredholmness, surjectivity,
  and the actual index are open for native derivatives. These algebraic
  acceptances do not themselves identify `fixed` with a geometric derivative.
* `corner_endSpectralRealization` assumes its displayed positive coercive
  bound. This premise is discharged by `exists_block_endSpectralRealization`
  and by the hypothesis-free unit-tilt theorem.
* The smooth-witness hypotheses in the completion statements mean exactly
  smoothness within the closed strip and the displayed almost-everywhere raw
  jet equality. No extension outside the strip, equation, or Fredholm
  property is an additional premise. The nonnegative-weight condition follows
  from the chosen admissible positive weight. Tilt conditions are discharged
  at tilt one. The exponent is the actual admissible exponent four.

## Remaining obstructions

1. P0: compare the common corner C¹ intervals with one actual end-frame and
   weight system; prove all derivative orders in every permitted chart, for all
   native strips and both boundary lines.
2. L1: actual pullback bundle frames with required bounds and end behavior;
   nonlinear charts preserving both branes; transition smoothness; section
   smoothness; weak-zero bootstrap; coverage of the fixed native quotient.
3. L2/L5: genuine completed end inverses at exponent four; global strip
   elliptic estimates and a Fredholm parametrix in the identical norm.
4. L6: actual cap/excision coordinates, native derivative comparison, integer
   Viterbo normalization and labelled-class comparison, compact-family bounds.
5. R1/R2: surjectivity of every actual full derivative at the chosen fixed J0,
   including stationary derivatives. The milestone explicitly pins
   `D.pairData false true = stripData`, so a generic interior perturbation
   cannot be substituted for the missing fixed-datum argument.
6. Exhaustive index-one and index-two native strip classification retaining
   `Floer.Strip.polygonClass`, not just an assigned Maslov integer. No actual
   index-one strip count or finite count theorem is proved here.

The precise mathematical gap in items 5--6 is the mixed rank-three boundary
problem along an arbitrary actual J0 strip: the lower boundary is the product
of the three circle tangent lines, whereas the upper boundary consists of
sphere tangent triples whose ambient derivatives sum to zero. In a holomorphic
trivialization the operator is a coupled Riemann--Hilbert problem. Neither an
exhaustive solution list with its native relative classes nor a bound on the
coupled partial indices after genuine end/cap comparison has been obtained. The two
verified model counterexamples and the actual projection theorem explain why
neither a total-index bound nor three scalar strip theorems fills this gap.

Planning estimates remain overlapping and uncertain: P0 all-orders comparison
1000--3000 lines; residual L1 geometric atlas/coverage 3000--7000; L2/L5/L6
6000--14000; R1/R2 3000--6000 after a valid fixed-datum mathematical argument.
An explicit mixed-strip classification has no calibrated estimate because the
required coupled boundary theorem has not been located or proved.
C0--C7 and U1/U2/U4/U5 remain the other lanes' responsibilities. This work uses
SLC2's actual geometry and energy results rather than reproving those contracts.

SOURCES TO DOWNLOAD: no identified paywalled source is being silently used.
The missing fixed-J0 coupled-strip classification/regularity argument is an
unresolved mathematical input, not a theorem number guessed from a citation.
No inconsistency of the V2 interface for this block is proved.

The commands below print every new public declaration's exact type and axioms.
-/

public noncomputable section

-- BlockF2Boundary
#check @JainFirst.Native.Slice.Block.stripTraceFourGrowingSide
#print axioms JainFirst.Native.Slice.Block.stripTraceFourGrowingSide
#check @JainFirst.Native.Slice.Block.norm_stripTraceFourGrowingSide_le
#print axioms JainFirst.Native.Slice.Block.norm_stripTraceFourGrowingSide_le
#check @JainFirst.Native.Slice.Block.stripTraceFourGrowingSide_realizes
#print axioms JainFirst.Native.Slice.Block.stripTraceFourGrowingSide_realizes
#check @JainFirst.Native.Slice.Block.strip_growing_trace_acceptance
#print axioms JainFirst.Native.Slice.Block.strip_growing_trace_acceptance
#check @JainFirst.Native.Slice.Block.ae_stripTraceFourGrowingSide_mem
#print axioms JainFirst.Native.Slice.Block.ae_stripTraceFourGrowingSide_mem

-- BlockF2Branes
#check @JainFirst.Native.Slice.Block.blockNondegenerate
#print axioms JainFirst.Native.Slice.Block.blockNondegenerate
#check @JainFirst.Native.Slice.Block.lowerParam_lagrangian
#print axioms JainFirst.Native.Slice.Block.lowerParam_lagrangian
#check @JainFirst.Native.Slice.Block.upperParam_lagrangian
#print axioms JainFirst.Native.Slice.Block.upperParam_lagrangian
#check @JainFirst.Native.Slice.Block.lowerBrane
#print axioms JainFirst.Native.Slice.Block.lowerBrane
#check @JainFirst.Native.Slice.Block.upperBrane
#print axioms JainFirst.Native.Slice.Block.upperBrane
#check @JainFirst.Native.Slice.Block.lowerBrane_support
#print axioms JainFirst.Native.Slice.Block.lowerBrane_support
#check @JainFirst.Native.Slice.Block.upperBrane_support
#print axioms JainFirst.Native.Slice.Block.upperBrane_support
#check @JainFirst.Native.Slice.Block.block_branes_valid
#print axioms JainFirst.Native.Slice.Block.block_branes_valid
#check @JainFirst.Native.Slice.Block.block_nondegeneratePair_v2
#print axioms JainFirst.Native.Slice.Block.block_nondegeneratePair_v2

-- BlockF2CommonDecay
#check @JainFirst.Native.Slice.Block.exists_common_inputC1_chart
#print axioms JainFirst.Native.Slice.Block.exists_common_inputC1_chart
#check @JainFirst.Native.Slice.Block.exists_common_outputC1_chart
#print axioms JainFirst.Native.Slice.Block.exists_common_outputC1_chart

-- BlockF2Coupling
#check @JainFirst.Native.Slice.Block.blockRotationVector
#print axioms JainFirst.Native.Slice.Block.blockRotationVector
#check @JainFirst.Native.Slice.Block.blockRotationVector_mem_upper
#print axioms JainFirst.Native.Slice.Block.blockRotationVector_mem_upper
#check @JainFirst.Native.Slice.Block.upperTangent_coordinate_surjective
#print axioms JainFirst.Native.Slice.Block.upperTangent_coordinate_surjective
#check @JainFirst.Native.Slice.Block.upperTangent_coordinate_image
#print axioms JainFirst.Native.Slice.Block.upperTangent_coordinate_image
#check @JainFirst.Native.Slice.Block.upperTangent_coordinate_finrank
#print axioms JainFirst.Native.Slice.Block.upperTangent_coordinate_finrank
#check @JainFirst.Native.Slice.Block.upperTangent_coordinate_not_line
#print axioms JainFirst.Native.Slice.Block.upperTangent_coordinate_not_line
#check @JainFirst.Native.Slice.Block.upperTangent_coordinate_not_totallyReal
#print axioms JainFirst.Native.Slice.Block.upperTangent_coordinate_not_totallyReal

-- BlockF2Decay
#check @JainFirst.Native.Slice.Block.strip_tendsto_atInput
#print axioms JainFirst.Native.Slice.Block.strip_tendsto_atInput
#check @JainFirst.Native.Slice.Block.strip_tendsto_atOutput
#print axioms JainFirst.Native.Slice.Block.strip_tendsto_atOutput
#check @JainFirst.Native.Slice.Block.strip_C1_decay_atInput
#print axioms JainFirst.Native.Slice.Block.strip_C1_decay_atInput
#check @JainFirst.Native.Slice.Block.strip_C1_decay_atOutput
#print axioms JainFirst.Native.Slice.Block.strip_C1_decay_atOutput

-- BlockF2EndsCompletion
#check @JainFirst.Native.Slice.Block.exists_strip_vanishingRepresentative
#print axioms JainFirst.Native.Slice.Block.exists_strip_vanishingRepresentative

-- BlockF2Morrey
#check @JainFirst.Native.Slice.Block.exists_strip_value_bound
#print axioms JainFirst.Native.Slice.Block.exists_strip_value_bound
#check @JainFirst.Native.Slice.Block.strip_smooth_value_eq_zero
#print axioms JainFirst.Native.Slice.Block.strip_smooth_value_eq_zero

-- BlockF2Nontrivial
#check @JainFirst.Native.Slice.Block.stripW1p_nontrivial
#print axioms JainFirst.Native.Slice.Block.stripW1p_nontrivial

-- BlockF2Operator
#check @JainFirst.Native.Slice.Block.blockStripJetOperator
#print axioms JainFirst.Native.Slice.Block.blockStripJetOperator
#check @JainFirst.Native.Slice.Block.blockStripJetOperator_ae
#print axioms JainFirst.Native.Slice.Block.blockStripJetOperator_ae
#check @JainFirst.Native.Slice.Block.norm_blockStripJetOperator_le
#print axioms JainFirst.Native.Slice.Block.norm_blockStripJetOperator_le
#check @JainFirst.Native.Slice.Block.cornerDbarCoefficient
#print axioms JainFirst.Native.Slice.Block.cornerDbarCoefficient
#check @JainFirst.Native.Slice.Block.cornerDbarCoefficient_apply
#print axioms JainFirst.Native.Slice.Block.cornerDbarCoefficient_apply
#check @JainFirst.Native.Slice.Block.cornerStripDbar
#print axioms JainFirst.Native.Slice.Block.cornerStripDbar
#check @JainFirst.Native.Slice.Block.cornerStripDbar_realizes
#print axioms JainFirst.Native.Slice.Block.cornerStripDbar_realizes

-- BlockF2RegularityObstruction
#check @JainFirst.Native.Slice.Block.rankThree_index_one_not_regular
#print axioms JainFirst.Native.Slice.Block.rankThree_index_one_not_regular
#check @JainFirst.Native.Slice.Block.rankThree_index_two_not_regular
#print axioms JainFirst.Native.Slice.Block.rankThree_index_two_not_regular

-- BlockF2Representative
#check @JainFirst.Native.Slice.Block.ClosedStripPoints
#print axioms JainFirst.Native.Slice.Block.ClosedStripPoints
#check @JainFirst.Native.Slice.Block.closedStripProjection
#print axioms JainFirst.Native.Slice.Block.closedStripProjection
#check @JainFirst.Native.Slice.Block.closedStripProjection_eq
#print axioms JainFirst.Native.Slice.Block.closedStripProjection_eq
#check @JainFirst.Native.Slice.Block.exists_strip_continuousRepresentative
#print axioms JainFirst.Native.Slice.Block.exists_strip_continuousRepresentative
#check @JainFirst.Native.Slice.Block.exists_strip_continuousRepresentative_with_boundary
#print axioms JainFirst.Native.Slice.Block.exists_strip_continuousRepresentative_with_boundary

-- BlockF2Sobolev
#check @JainFirst.Native.Slice.Block.stripInterior
#print axioms JainFirst.Native.Slice.Block.stripInterior
#check @JainFirst.Native.Slice.Block.stripW1p_hasWeakFDeriv
#print axioms JainFirst.Native.Slice.Block.stripW1p_hasWeakFDeriv
#check @JainFirst.Native.Slice.Block.stripSobolevValue
#print axioms JainFirst.Native.Slice.Block.stripSobolevValue
#check @JainFirst.Native.Slice.Block.stripSobolevValue_ae
#print axioms JainFirst.Native.Slice.Block.stripSobolevValue_ae
#check @JainFirst.Native.Slice.Block.norm_stripSobolevValue_le
#print axioms JainFirst.Native.Slice.Block.norm_stripSobolevValue_le
#check @JainFirst.Native.Slice.Block.stripW1p_eq_zero_of_value_eq_zero
#print axioms JainFirst.Native.Slice.Block.stripW1p_eq_zero_of_value_eq_zero
#check @JainFirst.Native.Slice.Block.stripSobolevValue_injective
#print axioms JainFirst.Native.Slice.Block.stripSobolevValue_injective

-- BlockF2Spectral
#check @JainFirst.Native.Slice.Block.lowerBrane_tangentAt_iff
#print axioms JainFirst.Native.Slice.Block.lowerBrane_tangentAt_iff
#check @JainFirst.Native.Slice.Block.upperBrane_tangentAt_iff
#print axioms JainFirst.Native.Slice.Block.upperBrane_tangentAt_iff
#check @JainFirst.Native.Slice.Block.corner_endSpectralRealization
#print axioms JainFirst.Native.Slice.Block.corner_endSpectralRealization
#check @JainFirst.Native.Slice.Block.exists_block_endSpectralRealization
#print axioms JainFirst.Native.Slice.Block.exists_block_endSpectralRealization
#check @JainFirst.Native.Slice.Block.unitTilt_endSpectralRealization
#print axioms JainFirst.Native.Slice.Block.unitTilt_endSpectralRealization
#check @JainFirst.Native.Slice.Block.block_admissibleExponent_four
#print axioms JainFirst.Native.Slice.Block.block_admissibleExponent_four
#check @JainFirst.Native.Slice.Block.unitTilt_nondegeneratePair_v2
#print axioms JainFirst.Native.Slice.Block.unitTilt_nondegeneratePair_v2

-- BlockF2Trace
#check @JainFirst.Native.Slice.Block.stripTraceFourGrowing
#print axioms JainFirst.Native.Slice.Block.stripTraceFourGrowing
#check @JainFirst.Native.Slice.Block.norm_stripTraceFourGrowing_le
#print axioms JainFirst.Native.Slice.Block.norm_stripTraceFourGrowing_le
#check @JainFirst.Native.Slice.Block.stripTraceFourGrowing_realizes
#print axioms JainFirst.Native.Slice.Block.stripTraceFourGrowing_realizes

-- BlockF2TraceBound
#check @JainFirst.Native.Slice.Block.continuousOn_stripJet
#print axioms JainFirst.Native.Slice.Block.continuousOn_stripJet
#check @JainFirst.Native.Slice.Block.strip_fourth_boundary_estimate
#print axioms JainFirst.Native.Slice.Block.strip_fourth_boundary_estimate

-- BlockF2Translation
#check @JainFirst.Native.Slice.Block.completeSpace_stripW1p
#print axioms JainFirst.Native.Slice.Block.completeSpace_stripW1p
#check @JainFirst.Native.Slice.Block.strip_translation_jet_ne_zero
#print axioms JainFirst.Native.Slice.Block.strip_translation_jet_ne_zero
#check @JainFirst.Native.Slice.Block.exists_strip_translation_slice
#print axioms JainFirst.Native.Slice.Block.exists_strip_translation_slice
#check @JainFirst.Native.Slice.Block.strip_slice_codimension
#print axioms JainFirst.Native.Slice.Block.strip_slice_codimension
#check @JainFirst.Native.Slice.Block.strip_slice_surjective
#print axioms JainFirst.Native.Slice.Block.strip_slice_surjective
#check @JainFirst.Native.Slice.Block.strip_slice_index_acceptance
#print axioms JainFirst.Native.Slice.Block.strip_slice_index_acceptance
#check @JainFirst.Native.Slice.Block.strip_slice_index_one_bijective
#print axioms JainFirst.Native.Slice.Block.strip_slice_index_one_bijective
#check @JainFirst.Native.Slice.Block.strip_slice_index_two_finrank
#print axioms JainFirst.Native.Slice.Block.strip_slice_index_two_finrank

-- BlockF2WeightedValues
#check @JainFirst.Native.Slice.Block.exists_strip_weighted_value_bound
#print axioms JainFirst.Native.Slice.Block.exists_strip_weighted_value_bound
#check @JainFirst.Native.Slice.Block.signedStripReading
#print axioms JainFirst.Native.Slice.Block.signedStripReading
#check @JainFirst.Native.Slice.Block.norm_signedStripReading_le
#print axioms JainFirst.Native.Slice.Block.norm_signedStripReading_le
#check @JainFirst.Native.Slice.Block.signedStripReading_realizes
#print axioms JainFirst.Native.Slice.Block.signedStripReading_realizes

