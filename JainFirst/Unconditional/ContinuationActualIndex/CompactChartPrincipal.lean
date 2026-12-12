module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactPrincipalReadback
public import JainFirst.Unconditional.ContinuationActualIndex.ActualHeldCompactClock
public import JainFirst.Unconditional.ContinuationActualIndex.StateExactFrameClock
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactChart
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Compactify the original time-dependent principal in its actual product frame.
The given section and the retracted tube agree at every vertical zero. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open Floer.V4.StripProductTransport Native.StripAnalysis


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "hω" => sphereProductForm_isSymplectic D
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "CompactFeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × CompactFeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance indexCompactReadCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance indexCompactReadCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance indexCompactReadCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance indexCompactReadCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance indexCompactReadCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance indexCompactReadContinuationEndFeatureJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local instance indexCompactReadContinuationEndFeatureJetProper : ProperSpace Jet :=
  FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Sclosed" => Floer.closedStrip
local instance indexCompactReadFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {O K : Set (D → UnitSphere)}

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem exists_matchingCompactChartPrincipal
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (u : C(Square, Target)) {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (Ft : StripProductTransport u)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u (continuationRetainedCertFrameSphereProduct u Ft).matrix)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (hMap : S.map 0 = u)
    (hFrame : ∀ z v (h0 : (0 : Fibre) ∈ ball 0 S.radius),
      ((S.tube_frame z 0 h0).symm v : Fibre) = (Ft.tangentFromModel (stripParameter z.1,chordParameter z.2) v : Fibre))
    (normalize : A → Target) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo incl univ U) (hleft : LeftInverse normalize incl) :
    let F := continuationRetainedCertFrameSphereProduct u Ft
    let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
    let χ := ell.prodMk (cobordismFixedBoundaryFeature incl u F.matrix)
    ContDiffOn ℝ ∞ (stripMap χ) Sclosed →
    ∃ J : C(Square,AlmostComplexStructure Fibre),
      (∀ q, (modelSymplecticForm u).Compatible (J q)) ∧ ∀ z ∈ Sclosed,
        C.statePrincipal z = (J (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap := by
  intro F ell χ hχ
  let f (x : Feature × Fibre) := T.smoothReadout (x.1.2,x.2)
  let c (x : Feature) : Point := (x.1,x.2.1)
  have hc : ContDiff ℝ ∞ c := contDiff_fst.prodMk contDiff_snd.fst
  have hf : ContDiff ℝ ∞ f := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hCentre (q : Square) : f (χ q,0) = incl (u q) := by
    have H := T.exact_readout q 0 (mem_ball_self T.radius_pos)
    rw [T.center_eq] at H
    exact H.symm
  have hExact (q : Square) (v : Fibre) :
      vertical f (χ q,0) v = mfderiv I 𝓘(ℝ,A) incl (u q) (Ft.tangentFromModel q v) := by
    let x := cobordismFixedBoundaryFeature incl u F.matrix q
    have hV : vertical f (χ q,0) = fiberDerivative T.smoothReadout (x,0) := by
      have hF := hasFDerivAt_fiberDerivative f (hf.differentiable (by simp) (χ q,0))
      have hT := hasFDerivAt_fiberDerivative T.smoothReadout
        (T.readout_smooth.differentiable (by simp) (x,0))
      change fiberDerivative f (χ q,0) = fiberDerivative T.smoothReadout (x,0)
      exact hF.unique hT
    exact (DFunLike.congr_fun (hV.trans (T.center_deriv q)) v).trans (F.matrix_eq q v)
  obtain ⟨J,hComp,hEq,_,hJs⟩ := exists_actualCompactPrincipal_of_literalReadout D₀
    (hω).isNondegenerate incl normalize hU hN hiU hleft u χ c hc f hf hCentre
    Ft.tangentFromModel hExact (modelSymplecticForm u) (form_transport u Ft) hχ
  refine ⟨J,hComp,?_⟩
  let a (z : Point) : Square := (stripParameter z.1,chordParameter z.2)
  let e (z : Point) : Fibre ≃L[ℝ] Fibre := Ft.tangentFromModel (a z)
  have hx (z : Point) (_hz : z ∈ Floer.openStrip) : S.tube (z,0) = stripMap u z :=
    ((S.map_zero (a z)).trans (S.compactTube_pullback z 0)).symm.trans
      (congrArg (fun m ↦ m (a z)) hMap)
  have he (z : Point) (_hz : z ∈ Floer.openStrip) :
      (show Fibre ≃L[ℝ] Fibre from (S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm) = e z := by
    apply ContinuousLinearEquiv.ext
    funext w
    exact hFrame z w _
  let τ (z : Point) := c (χ (a z))
  have hτ (z : Point) (hz : z ∈ Floer.openStrip) :
      D₀.complexStructure.tangentEndomorphism (τ z,stripMap u z) =
        (family.data a₀).complexStructure.tangentEndomorphism (z,stripMap u z) := by
    have h : τ z = (continuationBoundedLength 1 z.1,z.2) :=
      Prod.ext (hl z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz)))
    rw [h]
    exact actualHeldContinuation_structure_at_original_compactClock family a₀ z (stripMap u z)
  apply C.statePrincipal_eq_exactFrameAndClock
    (fun z : Point ↦ (J (a z)).toLinearMap.toContinuousLinearMap)
    hJs.continuousOn (stripMap u) e τ hx he hτ
  intro z _ v
  change (J (a z)) v = _
  rw [hEq (a z), AlmostComplexStructure.transport_apply, ContinuationData.targetStructure_apply]
  rfl

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
