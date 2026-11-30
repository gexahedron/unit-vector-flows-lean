module

public import JainFirst.Native.BlockFTangents
public import JainFirst.Native.BlockFWeights

/-!
# SLF endpoint results and analytic obstruction ledger

This is partial progress on P0, not completion of SLF. In particular, there is no
block theorem of `FredholmIndexAcceptance`, `NativeChartCoverageAcceptance`,
`NativeRegularityAcceptance`, `CoherentRegularityAcceptance`, or
`AllIndexRegularityAcceptance` in these files, and no finite index-one strip list.
The actual strip differential and its scalar-square theorem are not constructed.

## Results and hypotheses

`nondegeneratePair` is literally the frozen pair acceptance for `stripData`, identity
Hamiltonian flow, and the two defining-map tangent planes. `BlockFTangents` proves
that these planes are the differential images of the actual brane parametrizations
at all corners, and that the parametrizations cover precisely the boundary labels.
The geometric restrictions are `t ≠ 0` and `t ^ 2 < 3`. At `t = 1`,
`unitTilt_nondegeneratePair` has no hypotheses.

The actual corner-chart derivative is `cornerFrame`. The limiting `J₀` in this
frame is `cornerStructure`. The spectral estimates apply in this frame's model norm,
uniformly over all four corners and both signs of every sufficiently small weight.
`unitTilt_admissible_corner_weight` has no hypotheses. The zero-kernel assertion is
about smooth one-dimensional chord paths, not a surjective two-dimensional operator.
The test-path hypotheses are exactly `C¹`, the two actual endpoint planes, and, for
the kernel assertion, the eigenvalue equation in the open time interval.

`stationary_exponentialChordAsymptotics` proves the exact frozen all-orders predicate
for a native strip under the explicit hypothesis `¬u.Nonstationary`, at every real
rate. This hypothesis is not proved for arbitrary strips. The tangent-image equalities
have the explicit additional membership hypothesis that the parametrized point lies
on the other boundary label; they concern corners only. There are no open analytic
premises in the proved endpoint statements, and no conditional Fredholm or regularity
theorem is presented as a completed result.

## Contract receipts

Source texts were extracted into `.lake/scratch_SLF/` using bundled Python and pypdf.
`source_receipts.json` records exact local filenames, hashes and PDF page counts.
Schmaeschke and Evans--Lekili were also opened directly from arXiv. Locations below
are one-based PDF pages, verified against the extracted text.

* P0: Schmaeschke, arXiv:1606.05327v1, Proposition 5.9 and Theorem 5.10, p. 49.
  The source uses actual Banach map spaces and a weight below the end spectral gap.
  Our adaptation supplies the actual identity flow, transverse tangent images,
  one common small weight, and stationary all-orders decay. Decay of every
  nonstationary native strip in the frozen charts remains open.
* L1: Oh II, Theorem 15.1.2, pp. 136--137, and the weak-zero/smooth-solution
  identification on p. 138. The missing adaptation is the intrinsic weighted trace,
  bundle and nonlinear chart realization for every native strip. The finite-dimensional
  brane maps above do not constitute those Sobolev map charts.
* L2/L5/L6: Oh II, Theorem 15.1.3, p. 138, and Section 15.3, pp. 144--146;
  Schmaeschke, Theorem 5.10, p. 49, and linear/index theory, pp. 51--58;
  McDuff--Salamon, Theorem C.1.10, p. 598, and Theorem C.4.2, p. 615.
  Compact Riemann--Roch is not the punctured strip index theorem. The actual
  restriction/insertion maps, two-sided weighted end inverse, capping coordinates,
  native derivative comparison and Viterbo normalization are not constructed here.
  The zero clean-intersection tangent rank above is not a Fredholm-index calculation.
* R1/R2: Schmaeschke, Theorems 6.2, 6.5, 6.6 and 6.10, pp. 59, 62--64.
  The last evaluation assertion concerns distinct tuples (Definition 6.7, p. 64).
  No admissible common Banach perturbation family covering the native block strips
  or surjective stationary completed state operator is supplied here.
* Evans--Lekili, arXiv:1401.4073v3, Lemma 3.3.1, pp. 7--8, concerns discs with
  one homogeneous boundary label. Its action fields must preserve that label.
  It does not supply regularity for the two different labels of these mixed strips.
  The local Oh 1993 Part I PDF, p. 3, explicitly notes that its displayed minimal
  Maslov-number restriction excludes equators in `S²`; that theorem cannot be
  substituted for the required Maslov-two block construction.

No missing paywalled source was needed for these endpoint proofs. No source was
used as an unproved Lean premise. The algebraic and spectral proofs reuse the
integrated library, including `nondegeneratePair_zero`, `vertex_mvfderiv_isCompl`,
the actual embedding derivatives, and the two chord spectral estimate theorems.

## Precise remaining work

1. P0-DECAY-ALL-ORDERS and cylindrical norm data for nonstationary native strips.
2. L1: actual pullback-bundle frames along every strip; equivalence of the frozen
   closed-span completion with weak `W¹,p` and its curved trace; a nonlinear chart
   atlas with smooth CR section, weak bootstrap, and coverage of all native solutions.
3. L2/L5/L6: construct the actual completed derivative and end inverses. Construct
   a `PolygonFredholm.CappingData` for each native strip, prove both
   `CompactComparison` and `RealizesLinearization`, and compare its integer with
   the geometric Maslov--Viterbo index. Construct a translation slice before
   subtracting the orbit dimension. Prove the required family uniformity.
4. R1/R2: prove surjectivity at every relevant strip for `J₀`, or construct one
   permitted small perturbation fixing the boundary `J₀` and realize the existing
   universal-regularity engine on all native solutions. Endpoint kernel exclusion
   does not establish the stationary completed strip operator's surjectivity.
5. Construct the geometric strip index on the native translation quotient and
   classify the actual index-one strips, retaining `Floer.Strip.polygonClass`.
   Neither finite disc evaluation fibres nor the four-element chord set prove
   finiteness of this strip quotient.

The frozen acceptance templates are unchanged. No inconsistency in them is proved.
One required specialization is still absent: `NativeRegularityAcceptance` is stated
on `Geometry.Configurations` for polygons, whereas the raw block carrier is
`Floer.Strip stripData input output`. The actual unary strip-to-configuration adapter
and completed derivative are needed before that acceptance can be instantiated.

Size estimates remain uncertain. The inherited `SliceAudit` estimate is 2500--5000
new lines for the strip index/Sobolev/Fredholm/regularity package, and 700--1800 for
finite translation quotients, weights and the differential after analysis. The broader
source-contract estimates are L1 3000--7000, L2/L5/L6 6000--14000 (overlapping L1),
and R1/R2 3000--6000 after L1. These are planning ranges, not measured remaining
proof sizes. This partial endpoint work does not calibrate an explicit mixed-strip
classification or justify closing any of those packages. C0--C7 and U1/U2/U4/U5
remain the other lanes' responsibilities and are not reproved here.

The commands below print every public theorem's exact signature and axiom set.
-/

public noncomputable section

#check @JainFirst.Native.Slice.Block.lowerTangent_eq
#print axioms JainFirst.Native.Slice.Block.lowerTangent_eq
#check @JainFirst.Native.Slice.Block.upperTangent_eq
#print axioms JainFirst.Native.Slice.Block.upperTangent_eq
#check @JainFirst.Native.Slice.Block.identity_hamiltonianFlow
#print axioms JainFirst.Native.Slice.Block.identity_hamiltonianFlow
#check @JainFirst.Native.Slice.Block.nondegeneratePair
#print axioms JainFirst.Native.Slice.Block.nondegeneratePair
#check @JainFirst.Native.Slice.Block.corner_tangent_inf_eq_bot
#print axioms JainFirst.Native.Slice.Block.corner_tangent_inf_eq_bot
#check @JainFirst.Native.Slice.Block.corner_tangent_finrank
#print axioms JainFirst.Native.Slice.Block.corner_tangent_finrank
#check @JainFirst.Native.Slice.Block.corner_clean_finrank
#print axioms JainFirst.Native.Slice.Block.corner_clean_finrank
#check @JainFirst.Native.Slice.Block.cornerFrame_eq
#print axioms JainFirst.Native.Slice.Block.cornerFrame_eq
#check @JainFirst.Native.Slice.Block.corner_planes_isCompl
#print axioms JainFirst.Native.Slice.Block.corner_planes_isCompl
#check @JainFirst.Native.Slice.Block.exists_corner_spectralGap
#print axioms JainFirst.Native.Slice.Block.exists_corner_spectralGap
#check @JainFirst.Native.Slice.Block.stationary_exponentialChordAsymptotics
#print axioms JainFirst.Native.Slice.Block.stationary_exponentialChordAsymptotics

#check @JainFirst.Native.Slice.Block.contMDiff_lowerParam
#print axioms JainFirst.Native.Slice.Block.contMDiff_lowerParam
#check @JainFirst.Native.Slice.Block.contMDiff_upperParam
#print axioms JainFirst.Native.Slice.Block.contMDiff_upperParam
#check @JainFirst.Native.Slice.Block.range_lowerParam
#print axioms JainFirst.Native.Slice.Block.range_lowerParam
#check @JainFirst.Native.Slice.Block.range_upperParam
#print axioms JainFirst.Native.Slice.Block.range_upperParam
#check @JainFirst.Native.Slice.Block.lowerParam_derivative_injective
#print axioms JainFirst.Native.Slice.Block.lowerParam_derivative_injective
#check @JainFirst.Native.Slice.Block.upperParam_derivative_injective
#print axioms JainFirst.Native.Slice.Block.upperParam_derivative_injective
#check @JainFirst.Native.Slice.Block.lowerParam_range_le_tangent
#print axioms JainFirst.Native.Slice.Block.lowerParam_range_le_tangent
#check @JainFirst.Native.Slice.Block.upperParam_range_le_tangent
#print axioms JainFirst.Native.Slice.Block.upperParam_range_le_tangent
#check @JainFirst.Native.Slice.Block.lowerParam_range_eq_tangent
#print axioms JainFirst.Native.Slice.Block.lowerParam_range_eq_tangent
#check @JainFirst.Native.Slice.Block.upperParam_range_eq_tangent
#print axioms JainFirst.Native.Slice.Block.upperParam_range_eq_tangent

#check @JainFirst.Native.Slice.Block.exists_corner_weighted_spectralGap
#print axioms JainFirst.Native.Slice.Block.exists_corner_weighted_spectralGap
#check @JainFirst.Native.Slice.Block.exists_uniform_corner_spectralGap
#print axioms JainFirst.Native.Slice.Block.exists_uniform_corner_spectralGap
#check @JainFirst.Native.Slice.Block.exists_admissible_corner_weight
#print axioms JainFirst.Native.Slice.Block.exists_admissible_corner_weight
#check @JainFirst.Native.Slice.Block.exists_uniform_corner_no_small_eigenvalues
#print axioms JainFirst.Native.Slice.Block.exists_uniform_corner_no_small_eigenvalues
#check @JainFirst.Native.Slice.Block.unitTilt_nondegeneratePair
#print axioms JainFirst.Native.Slice.Block.unitTilt_nondegeneratePair
#check @JainFirst.Native.Slice.Block.unitTilt_admissible_corner_weight
#print axioms JainFirst.Native.Slice.Block.unitTilt_admissible_corner_weight
