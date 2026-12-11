module

public import JainFirst.Analysis.SpatialCoefficientFirstJetLp
public import JainFirst.Pairwise.NativePrescribedTransportHamiltonianGauge
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Native.StripAnalysis.FibreGaugeTransportedSymbol
public import JainFirst.Native.StripAnalysis.ExactFibreGaugeFredholm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianFirstJet
import all JainFirst.Floer.V4.PairExistence.SpatialTubeShiftedHamiltonian
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The actual completed Hamiltonian operator in the prescribed transport frame

The original retained packet supplies one bounded raw coefficient at its
literal zero state. Its native coefficient germs identify every raw jet,
and its actual completed derivative identifies the completed source
operator. The target coefficient is then the explicit bounded expression
A M J(B) for the same prescribed forward and reverse frame maps.

The target coefficient bound, raw Hamiltonian identity and completed
factorization are conclusions. Fredholmness and index are transferred
only from the original packet's certificate; no target Fredholm or
coefficient premise is supplied. No packet, physical strip, transport,
weight, full brane or endpoint path is reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Analysis
open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

local instance prescribedCompletedFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Use the original finite-feature normed structures. -/
private local instance prescribedCompletedJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance prescribedCompletedJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance prescribedCompletedStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (planes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

section AutonomousReadback

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

/-- At zero displacement the full continuation jet is the full pair jet
for the literal autonomous datum. The Hamiltonian is not set to zero. -/
private theorem autonomous_zeroJet_readback
    (T : SpatialStripTube I (M := M) δ planes)
    {K : ContinuationData form} {A : StripData form}
    (hK : K = ContinuationData.ofStripData A)
    (z : Point) (j : E × E × E) :
    j.2.1 + T.continuationPrincipalInFrame K z 0 j.2.2 +
        fderiv ℝ (T.continuationZerothResidualInFrame K z) 0 j.1 =
      T.shiftedPairFirstJet A (fun _ : Point ↦ (0 : E)) z j := by
  have hPrincipal (x : E) :
      T.continuationPrincipalInFrame K z x = T.pairPrincipalInFrame A z x := by
    rw [hK]
    simp only [SpatialStripTube.continuationPrincipalInFrame,
      SpatialStripTube.pairPrincipalInFrame, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]
  have hZeroth :
      T.continuationZerothResidualInFrame K z = T.pairZerothResidualInFrame A z := by
    funext x
    rw [hK]
    simp only [SpatialStripTube.continuationZerothResidualInFrame,
      SpatialStripTube.pairZerothResidualInFrame, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]
  have hShift :
      T.shiftedPairResidual (fun _ : Point ↦ (0 : E)) A z =
        T.pairZerothResidualInFrame A z := by
    funext x
    simp only [SpatialStripTube.shiftedPairResidual, fderivWithin_const_apply,
      zero_apply, _root_.map_zero, zero_add]
  change j.2.1 + T.continuationPrincipalInFrame K z 0 j.2.2 +
      fderiv ℝ (T.continuationZerothResidualInFrame K z) 0 j.1 =
    j.2.1 + T.pairPrincipalInFrame A z 0 j.2.2 +
      fderiv ℝ (T.shiftedPairResidual (fun _ : Point ↦ (0 : E)) A z) 0 j.1
  rw [hPrincipal, hZeroth, hShift]

end AutonomousReadback

section Packet

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Fibre" => Dart Edge → R²
local notation "Coefficient" => ((Fibre × Fibre × Fibre) →L[ℝ] Fibre)
local notation "FeatureJet" => CompactReadoutJet (Dart Edge)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Choose one bounded symbol for the original packet at its literal zero
state. It represents every raw jet and exactly the same completed
linearization. No target frame or target operator has been chosen yet. -/
theorem exists_retainedCompact_zeroState_coefficient
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ) :
    ∃ M : Lp Coefficient ∞ μStrip,
      stripJetOperator δ P.reference.planes 4 M = P.linearization ∧
      (∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
        M z j = j.2.1 +
          P.reference.tube.continuationPrincipalInFrame
            (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0 j.2.2 +
          fderiv ℝ (P.reference.tube.continuationZerothResidualInFrame
            (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z) 0 j.1) := by
  let G : FeatureJet × Fibre → Fibre →L[ℝ] Fibre := fun q ↦ P.principal (p₀, q)
  let F : FeatureJet × Fibre → Fibre := fun q ↦ P.zeroth (p₀, q)
  have hG : ContDiffOn ℝ ∞ G
      (P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius) :=
    P.principal_smooth.comp
      ((contDiffOn_const (c := p₀)).prodMk contDiffOn_id)
      (fun q hq ↦ ⟨mem_univ p₀, hq⟩)
  have hF : ContDiffOn ℝ ∞ F
      (P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius) :=
    P.zeroth_smooth.comp
      ((contDiffOn_const (c := p₀)).prodMk contDiffOn_id)
      (fun q hq ↦ ⟨mem_univ p₀, hq⟩)
  have hMargin : ‖(0 : Point →ᵇ Fibre)‖ < P.reference.tube.radius := by
    simpa only [norm_zero] using P.reference.tube.radius_pos
  have hZeroDerivative (z : Point) (_hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (fun _ : Point ↦ (0 : Fibre)) Floer.closedStrip z‖ ≤ 0 := by
    rw [fderivWithin_const_apply, norm_zero]
  have hBackground :
      closure (range P.reference.background) ⊆ P.reference.backgroundDomain := by
    simpa only [boundedCompositionDomain, Set.mem_ofPred_eq] using P.reference.background_mem
  obtain ⟨M, hM⟩ := exists_spatialCoefficientFirstJet_lp
    P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
    P.reference.tube.radius hBackground G F hG hF
    (0 : Point →ᵇ Fibre) contDiffOn_const hMargin 0 le_rfl hZeroDerivative
  have hp : p₀ ∈ compactNeckNeighborhood p₀.1 := by
    change p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)
    constructor <;> linarith
  have h0 : (0 : Fibre) ∈ ball 0 P.reference.tube.radius := by
    simpa only [mem_ball_zero_iff, norm_zero] using P.reference.tube.radius_pos
  have hRaw : ∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
      M z j = j.2.1 +
        P.reference.tube.continuationPrincipalInFrame
          (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0 j.2.2 +
        fderiv ℝ (P.reference.tube.continuationZerothResidualInFrame
          (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z) 0 j.1 := by
    filter_upwards [hM, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hMz hz j
    have hPrincipal :
        G (P.reference.background z, 0) =
          P.reference.tube.continuationPrincipalInFrame
            (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0 :=
      P.principal_native p₀ hp z hz 0 h0
    have hZeroth :
        (fun x : Fibre ↦ F (P.reference.background z, x)) =ᶠ[𝓝 (0 : Fibre)]
          P.reference.tube.continuationZerothResidualInFrame
            (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      exact P.zeroth_native p₀ hp z hz x hx
    have hm := hMz j
    change M z j = spatialCoefficientFirstJet G F (P.reference.background z) 0
      (fderivWithin ℝ (fun _ : Point ↦ (0 : Fibre)) Floer.closedStrip z (0, 1)) j at hm
    simpa only [fderivWithin_const_apply, zero_apply, spatialCoefficientFirstJet,
      _root_.map_zero, add_zero, hPrincipal, hZeroth.fderiv_eq] using hm
  refine ⟨M, ?_, hRaw⟩
  obtain ⟨_, _, _, _, _, hNative, _, _, _, _⟩ := P.nativeSection
  apply ContinuousLinearMap.ext
  intro b
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ P.reference.planes 4 M b, hNative b, hRaw]
    with z hOp hNativeZ hRawZ
  rw [hOp, hNativeZ]
  exact hRawZ (b.val z)

/-- The original compact packet is transported to the literal prescribed
Tu frame. The target symbol is constructed from the original symbol and
the actual bounded full-jet maps. Source Fredholmness is only transferred
as a conditional conclusion, and target surjectivity is equivalent to
surjectivity of the same original completed derivative. -/
theorem exists_retainedCompact_prescribedTransport_operator
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    {A₀ : StripData (sphereProductForm (Dart Edge))}
    (hAutonomous : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    {Acoord : StripData (sphereProductForm (Dart Edge))}
    {L₀ L₁ : Set Target} {γ : C(ChordInterval, Target)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {coordinates : ChordFlowCoordinates Acoord L₀ L₁ γ V}
    (flow : ChordRotationFlow coordinates)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC u.map) d))
    (hTu : ∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (coordinates.straightC u.map) d) (Tu d).matrix)
    (hEnd : ContinuationStripFullEndJets u δ) (hδ : 0 ≤ δ) :
    let F := (flow.prescribedPhysicalRotationField u.map Tu).ambientFrame
    let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
    ∃ (M : Lp Coefficient ∞ μStrip)
      (S : SpatialStripTube (sphereProductModel (Dart Edge)) (M := Target) δ Q)
      (forward : StripFibreMap P.reference.planes Q)
      (reverse : StripFibreMap Q P.reference.planes)
      (e : StripW1p δ P.reference.planes 4 ≃L[ℝ] StripW1p δ Q 4)
      (t : StripLp (E := Fibre) 4 ≃L[ℝ] StripLp (E := Fibre) 4),
      let N := forward.transportedSymbol reverse M
      stripJetOperator δ P.reference.planes 4 M = P.linearization ∧
      (∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
        M z j = P.reference.tube.shiftedPairFirstJet A₀
          (fun _ : Point ↦ (0 : Fibre)) z j) ∧
      S.map 0 = u.map ∧
      (∀ z v (h0 : (0 : Fibre) ∈ ball 0 S.radius),
        ((S.tube_frame z 0 h0).symm v : Fibre) =
          (F.frame (stripParameter z.1, chordParameter z.2) v : Fibre)) ∧
      (∀ b s, S.map b (chordStart, s) = output s ∧
        S.map b (chordFinish, s) = input s) ∧
      (∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈ range j₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁) ∧
      forward.toFun = ambientFrameChange g.ambientFrame F ∧
      reverse.toFun = ambientFrameChange F g.ambientFrame ∧
      e.toContinuousLinearMap = forward.sourceMap δ 4 ∧
      e.symm.toContinuousLinearMap = reverse.sourceMap δ 4 ∧
      t.toContinuousLinearMap = forward.targetMap 4 ∧
      t.symm.toContinuousLinearMap = reverse.targetMap 4 ∧
      (∀ z v, reverse.toFun z (forward.toFun z v) = v) ∧
      (∀ z v, forward.toFun z (reverse.toFun z v) = v) ∧
      (∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
        N z j = S.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)) z j) ∧
      stripJetOperator δ Q 4 N =
        t.toContinuousLinearMap.comp
          (P.linearization.comp e.symm.toContinuousLinearMap) ∧
      (P.linearization.IsFredholm →
        (stripJetOperator δ Q 4 N).IsFredholm ∧
          (stripJetOperator δ Q 4 N).index = P.linearization.index) ∧
      (Surjective (stripJetOperator δ Q 4 N) ↔ Surjective P.linearization) := by
  let F := (flow.prescribedPhysicalRotationField u.map Tu).ambientFrame
  let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  obtain ⟨M, hOperator, hM⟩ := exists_retainedCompact_zeroState_coefficient P
  have hMGeometry : ∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
      M z j = P.reference.tube.shiftedPairFirstJet A₀
        (fun _ : Point ↦ (0 : Fibre)) z j := by
    filter_upwards [hM] with z hz j
    exact (hz j).trans
      (autonomous_zeroJet_readback P.reference.tube hAutonomous z j)
  obtain ⟨S, forward, reverse, e, t, hMap, hFrame, hEnds, hSides,
      hForward, hReverse, he, heInv, ht, htInv, hBA, hAB,
      _hJet, _hValue, hForwardJet, hReverseJet⟩ :=
    exists_retained_to_prescribedTransport_hamiltonianGauge
      hAutonomous (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
      flow g Tu hTu hEnd hδ
  let N : Lp Coefficient ∞ μStrip := forward.transportedSymbol reverse M
  have hOpen : ∀ᵐ z ∂μStrip, z ∈ Floer.openStrip :=
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hBAae : ∀ᵐ z ∂μStrip, ∀ v : Fibre,
      reverse.toFun z (forward.toFun z v) = v :=
    Filter.Eventually.of_forall hBA
  have hABae : ∀ᵐ z ∂μStrip, ∀ v : Fibre,
      forward.toFun z (reverse.toFun z v) = v :=
    Filter.Eventually.of_forall hAB
  have hReverseAE : ∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
      P.reference.tube.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)) z
          (stripFibreJetField reverse.toFun z j) =
        reverse.toFun z
          (S.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)) z j) := by
    filter_upwards [hOpen] with z hz j
    exact hReverseJet z hz j
  have hNGeometry : ∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
      N z j = S.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)) z j :=
    forward.transportedSymbol_eq_geometricJet reverse M
      (P.reference.tube.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)))
      (S.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)))
      hMGeometry hReverseAE hABae
  have hIntertwines : ∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
      N z (stripFibreJetField forward.toFun z j) = forward.toFun z (M z j) := by
    filter_upwards [hNGeometry, hMGeometry, hOpen] with z hNz hMz hz j
    calc
      N z (stripFibreJetField forward.toFun z j) =
          S.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)) z
            (stripFibreJetField forward.toFun z j) := hNz _
      _ = forward.toFun z
          (P.reference.tube.shiftedPairFirstJet A₀ (fun _ : Point ↦ (0 : Fibre)) z j) :=
        hForwardJet z hz j
      _ = forward.toFun z (M z j) := congrArg (forward.toFun z) (hMz j).symm
  have hFactor : stripJetOperator δ Q 4 N =
      t.toContinuousLinearMap.comp (P.linearization.comp e.symm.toContinuousLinearMap) := by
    rw [ht, heInv]
    exact hOperator ▸
      stripJetOperator_transportedSymbol δ P.reference.planes Q 4 forward reverse M
  have hFredholm : P.linearization.IsFredholm →
      (stripJetOperator δ Q 4 N).IsFredholm ∧
        (stripJetOperator δ Q 4 N).index = P.linearization.index := by
    intro hFred
    have hSource : (stripJetOperator δ P.reference.planes 4 M).IsFredholm :=
      hOperator.symm ▸ hFred
    have h := fredholm_index_stripJetOperator_of_exact_fibreGauge
      δ hδ P.reference.planes Q 4 forward reverse hBAae hABae M N hIntertwines hSource
    exact ⟨h.1, h.2.trans
      (congrArg (fun L : StripW1p δ P.reference.planes 4 →L[ℝ] StripLp (E := Fibre) 4 ↦
        L.index) hOperator)⟩
  have hSurjective :
      Surjective (stripJetOperator δ Q 4 N) ↔ Surjective P.linearization := by
    have h := surjective_stripJetOperator_iff_of_fibreGauge
      δ hδ P.reference.planes Q 4 forward reverse hBAae hABae M N hIntertwines
    exact hOperator ▸ h
  exact ⟨M, S, forward, reverse, e, t, hOperator, hMGeometry,
    hMap, hFrame, hEnds, hSides, hForward, hReverse,
    he, heInv, ht, htInv, hBA, hAB, hNGeometry, hFactor, hFredholm, hSurjective⟩

end Packet

end JainFirst.Unconditional.ContinuationBreakingFrames
