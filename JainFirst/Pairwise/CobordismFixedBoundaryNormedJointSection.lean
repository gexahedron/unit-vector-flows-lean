module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteTubeWindow
public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedStateReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedAt
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
public import JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Strips

/-! The exact original joint section for a normed parameter and the
same smoothly varying fixed-boundary data, on an open neighborhood of
its actual weighted centre. No parameter finite-dimensionality is used. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance normedJointFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Identify a jointly differentiable map's derivative from its two actual
axis restrictions. This is not a separate-differentiability assertion. -/
private theorem fixedBoundary_normedJoint_hasFDerivAt_coprod
    {X Λ Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X × Λ → Y} {A : X →L[ℝ] Y} {B : Λ →L[ℝ] Y}
    (a₀ : Λ) (hf : DifferentiableAt ℝ f (0,a₀))
    (hA : HasFDerivAt (fun x : X ↦ f (x,a₀)) A 0)
    (hB : HasFDerivAt (fun p : Λ ↦ f (0,p)) B a₀) :
    HasFDerivAt f (A.coprod B) (0,a₀) := by
  let D := fderiv ℝ f (0,a₀)
  have hD : HasFDerivAt f D (0,a₀) := hf.hasFDerivAt
  have hLeft : HasFDerivAt (fun x : X ↦ f (x,a₀)) (D.comp (ContinuousLinearMap.inl ℝ X Λ)) 0 :=
    hD.comp (0 : X) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : X) a₀)
  have hRight : HasFDerivAt (fun p : Λ ↦ f (0,p)) (D.comp (ContinuousLinearMap.inr ℝ X Λ)) a₀ :=
    hD.comp a₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : X) a₀)
  have hL : D.comp (ContinuousLinearMap.inl ℝ X Λ) = A := hLeft.unique hA
  have hR : D.comp (ContinuousLinearMap.inr ℝ X Λ) = B := hRight.unique hB
  rw [← hL, ← hR, ContinuousLinearMap.coprod_comp_inl_inr]
  exact hD

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := E) 4
local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Field" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun q : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯

local instance normedJointFiniteMaps : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance normedJointFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance normedJointFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance normedJointJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance normedJointJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance normedJointFiniteFeaturesMap : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance normedJointProperJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance normedJointProperModel : ProperSpace E := FiniteDimensional.proper ℝ E

/-- Certified original-tube joint section. The two slices retain the original
section and the already established actual parameter section. The transported
physical formula is asserted on the true dense smooth core; completed
nonsmooth states use its smooth extension, not a separate chart. -/
structure CobordismFixedBoundaryNormedJointSection
    (B : Λ → StripData form) (a₀ : Λ)
    (P : Λ → Range) (L : Λ →L[ℝ] Range)
    (K : Set (ℝ × M)) (margin : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_state : radius ≤ C.S.radius
  radius_geometric : radius ≤ T.radius
  radius_margin : radius ≤ margin
  window : ℝ
  window_pos : 0 < window
  sectionMap : (State × Λ) → Range
  open_slice : IsOpen (C.S.fullBoundedValue ⁻¹' ball 0 radius)
  zero_mem_slice : (0 : State) ∈ C.S.fullBoundedValue ⁻¹' ball 0 radius
  slice_subset_region : (C.S.fullBoundedValue ⁻¹' ball 0 radius) ⊆ C.S.region
  dense_smooth_core : ∀ b ∈ C.S.fullBoundedValue ⁻¹' ball 0 radius,
    b ∈ closure ((C.S.fullBoundedValue ⁻¹' ball 0 radius) ∩ C.S.core)
  actual_tail_avoids : ∀ b ∈ C.S.fullBoundedValue ⁻¹' ball 0 radius,
    ∀ z ∈ closedStrip, window ≤ |z.1| → (z.2, stripMap (C.S.map b) z) ∉ K
  joint_smooth : ContDiffOn ℝ ∞ sectionMap
    ((C.S.fullBoundedValue ⁻¹' ball 0 radius) ×ˢ (univ : Set Λ))
  state_reference : ∀ b ∈ C.S.fullBoundedValue ⁻¹' ball 0 radius,
    sectionMap (b,a₀) = C.sectionMap b
  parameter_at_center : ∀ a, sectionMap (0,a) = P a
  joint_derivative : HasFDerivAt sectionMap (C.linearization.coprod L) (0,a₀)
  actual_smooth_residual : ∀ b ∈ C.S.fullBoundedValue ⁻¹' ball 0 radius,
    ∀ ξ : Point → E, ContDiffOn ℝ ∞ ξ closedStrip →
      ((b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) →
      ∀ a, sectionMap (b,a) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
        (C.S.frame b z) (stripResidual (B a) (C.S.map b) z)

private theorem fixedBoundary_normedJoint_geometry
    {r R : ℝ} (hr : 0 < r) (hrS : r ≤ C.S.radius)
    {K : Set (ℝ × M)}
    (hTube : ∀ z ∈ closedStrip, R ≤ |z.1| → ∀ v ∈ ball (0 : E) r,
      (z.2, T.tube ((stripParameter z.1, chordParameter z.2),v)) ∉ K) :
    let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
    IsOpen U ∧ (0 : State) ∈ U ∧ U ⊆ C.S.region ∧
      (∀ b ∈ U, b ∈ closure (U ∩ C.S.core)) ∧
      (∀ b ∈ U, ∀ z : Point, C.S.fullBoundedValue b z ∈ ball (0 : E) r) ∧
      ∀ b ∈ U, ∀ z ∈ closedStrip, R ≤ |z.1| → (z.2, stripMap (C.S.map b) z) ∉ K := by
  let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
  have hU : IsOpen U := isOpen_ball.preimage C.S.fullBoundedValue.continuous
  have hU₀ : (0 : State) ∈ U := by
    change C.S.fullBoundedValue 0 ∈ ball 0 r
    rw [map_zero]
    exact mem_ball_self hr
  have hUS : U ⊆ C.S.region := by
    rw [C.S.region_eq_fullBoundedValue_preimage]
    exact preimage_mono (ball_subset_ball hrS)
  have hDense (b : State) (hb : b ∈ U) : b ∈ closure (U ∩ C.S.core) := by
    apply _root_.mem_closure_iff.2
    intro V hV hVb
    obtain ⟨w,hwV,hwC⟩ := _root_.mem_closure_iff.1 (C.S.region_subset_closure_core (hUS hb))
      (V ∩ U) (hV.inter hU) ⟨hVb, hb⟩
    exact ⟨w, hwV.1, hwV.2, hwC⟩
  have hBall (b : State) (hb : b ∈ U) (z : Point) :
      C.S.fullBoundedValue b z ∈ ball (0 : E) r := by
    apply mem_ball_zero_iff.mpr
    exact ((C.S.fullBoundedValue b).norm_coe_le_norm z).trans_lt (mem_ball_zero_iff.mp hb)
  refine ⟨hU,hU₀,hUS,hDense,hBall,?_⟩
  intro b hb z hz ht
  have hv := hTube z hz ht (C.S.fullBoundedValue b z) (hBall b hb z)
  have hVal : C.S.fullBoundedValue b z = C.S.value b ⟨z,hz⟩ := by
    rw [C.S.fullBoundedValue_apply, show closedStripValuePoint z = ⟨z,hz⟩ from
      Subtype.ext (closedStripValuePoint_coe hz)]
  rw [hVal, ← C.compactTube_eq, C.S.compactTube_pullback, ← C.S.stripMap_eq_tube (hUS hb) hz] at hv
  exact hv

private theorem fixedBoundary_normedJoint_spatialSection_eq_of_coeffs
    {g : Jets × E → E →L[ℝ] E} {f : Jets × E → E}
    (hg : ContDiffOn ℝ ∞ g (C.U ×ˢ ball 0 C.S.radius))
    (hf : ContDiffOn ℝ ∞ f (C.U ×ˢ ball 0 C.S.radius))
    (hg0 : g = C.principal) (hf0 : f = C.zerothResidual) :
    C.S.spatialSection (Z := Jets) C.background C.U C.U_open g f hg hf = C.sectionMap := by
  subst g
  subst f
  rfl

section Assembly

variable (B : Λ → StripData form) (a₀ : Λ)
  (hG : ContDiffOn ℝ ∞ (C.supportedParameterizedPrincipal B) (univ ×ˢ (C.U ×ˢ ball 0 C.S.radius)))
  (hD : ContDiffOn ℝ ∞ (C.supportedParameterizedZerothResidual B) (univ ×ˢ (C.U ×ˢ ball 0 C.S.radius)))
  (R : ℝ)

private def fixedBoundary_normedJointMap : State × Λ → Range :=
  C.S.spatialRelativeSection (Z := Jets) C.background C.U C.U_open a₀
    (C.supportedParameterizedPrincipal B) (C.supportedParameterizedZerothResidual B) hG hD R

private theorem fixedBoundary_normedJointMap_reference
    (hRef : ∀ q : ℝ × M, (B a₀).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (b : State) (hb : b ∈ C.S.region) :
    fixedBoundary_normedJointMap u C B a₀ hG hD R (b,a₀) = C.sectionMap b := by
  have hg0 : (fun p : Jets × E ↦ C.supportedParameterizedPrincipal B (a₀,p)) = C.principal :=
    funext (C.supportedParameterizedPrincipal_eq_referenceAt B a₀ hRef)
  have hd0 : (fun p : Jets × E ↦ C.supportedParameterizedZerothResidual B (a₀,p)) = C.zerothResidual :=
    funext (C.supportedParameterizedZerothResidual_eq_referenceAt B a₀ hRef)
  have h := C.S.spatialRelativeSection_reference (Z := Jets) C.background C.U C.U_open a₀
    (C.supportedParameterizedPrincipal B) (C.supportedParameterizedZerothResidual B) hG hD R C.background_mem b hb
  exact h.trans (congrFun (fixedBoundary_normedJoint_spatialSection_eq_of_coeffs u C _ _ hg0 hd0) b)

private theorem fixedBoundary_normedJointMap_parameter
    (hBase : ∀ z ∈ closedStrip, C.supportedParameterizedZerothResidual B (a₀,C.background z,0) = 0)
    (P : Λ → Range) (a : Λ)
    (hZeroB : ∀ t x, (B a).hamiltonian (t,x) = 0)
    (hPae : P a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z))
    (hTail : ∀ z ∈ openStrip, R ≤ |z.1| →
      C.supportedParameterizedZerothResidual B (a,C.background z,0) =
        C.supportedParameterizedZerothResidual B (a₀,C.background z,0)) :
    fixedBoundary_normedJointMap u C B a₀ hG hD R (0,a) = P a := by
  have hjet : (((0 : State)).val : Point → E × E × E) =ᵐ[μ] stripJet δ (fun _ ↦ (0 : E)) :=
    (Lp.coeFn_zero (E × E × E) 4 μ).trans (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
  have h := C.S.spatialRelativeSection_smoothCore (Z := Jets) C.background C.U C.U_open a₀
    (C.supportedParameterizedPrincipal B) (C.supportedParameterizedZerothResidual B) hG hD R
    C.background_mem hBase (fun _ ↦ (0 : E)) 0 C.S.zero_mem_region a contDiffOn_const hjet hTail
  apply Lp.ext
  filter_upwards [h, hPae, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzP hzO
  change fixedBoundary_normedJointMap u C B a₀ hG hD R (0,a) z = _ at hz
  rw [hz, hzP]
  simp only [fderivWithin_const_apply, zero_apply, map_zero, zero_add]
  exact congrArg (fun v : E ↦ Real.exp (δ * |z.1|) • v)
    (CobordismFixedBoundarySpatialSectionData.supportedParameterizedZerothResidual_eq_physical u C B a hZeroB hzO)

private theorem fixedBoundary_normedJointMap_smoothCore
    (hBase : ∀ z ∈ closedStrip, C.supportedParameterizedZerothResidual B (a₀,C.background z,0) = 0)
    (a : Λ) (hZeroB : ∀ t x, (B a).hamiltonian (t,x) = 0)
    (b : State) (hb : b ∈ C.S.region)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hj : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
    (hSmall : ∀ z ∈ closedStrip, ξ z ∈ ball 0 T.radius)
    (hTail : ∀ z ∈ openStrip, R ≤ |z.1| →
      C.supportedParameterizedZerothResidual B (a,C.background z,ξ z) =
        C.supportedParameterizedZerothResidual B (a₀,C.background z,ξ z)) :
    fixedBoundary_normedJointMap u C B a₀ hG hD R (b,a) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
        (C.S.frame b z) (stripResidual (B a) (C.S.map b) z) := by
  have h := C.S.spatialRelativeSection_smoothCore (Z := Jets) C.background C.U C.U_open a₀
    (C.supportedParameterizedPrincipal B) (C.supportedParameterizedZerothResidual B) hG hD R
    C.background_mem hBase ξ b hb a hξ hj hTail
  filter_upwards [h, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzO
  change fixedBoundary_normedJointMap u C B a₀ hG hD R (b,a) z = _ at hz
  exact hz.trans (congrArg (fun v : E ↦ Real.exp (δ * |z.1|) • v)
    (C.supportedParameterizedStateResidual_eq_physical B u.smooth a hZeroB ξ b hb hξ hj hSmall hzO))

end Assembly

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
private theorem fixedBoundary_normedJoint_frozen_on_window
    (B : Λ → StripData form) (a₀ : Λ)
    {K : Set (ℝ × M)}
    (hFreeze : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    {r R : ℝ} (hrT : r ≤ T.radius)
    (hTube : ∀ z ∈ closedStrip, R ≤ |z.1| → ∀ v ∈ ball (0 : E) r,
      (z.2, T.tube ((stripParameter z.1, chordParameter z.2),v)) ∉ K)
    (a : Λ) (z : Point) (hz : z ∈ openStrip) (ht : R ≤ |z.1|)
    (v : E) (hv : v ∈ ball 0 r) :
    C.supportedParameterizedZerothResidual B (a,C.background z,v) =
      C.supportedParameterizedZerothResidual B (a₀,C.background z,v) := by
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hh := hTube z hzC ht v hv
  exact (C.supportedParameterizedCoefficients_frozenAt B a a₀ z hzC v (ball_subset_ball hrT hv)
    ((hFreeze a _ (Or.inr hh)).trans (hFreeze a₀ _ (Or.inl rfl)).symm)).2

private theorem fixedBoundary_normedJoint_of_window
    (B : Λ → StripData form) (a₀ : Λ)
    (hG : ContDiffOn ℝ ∞ (C.supportedParameterizedPrincipal B) (univ ×ˢ (C.U ×ˢ ball 0 C.S.radius)))
    (hD : ContDiffOn ℝ ∞ (C.supportedParameterizedZerothResidual B) (univ ×ˢ (C.U ×ˢ ball 0 C.S.radius)))
    (hZeroB : ∀ a t x, (B a).hamiltonian (t,x) = 0)
    {K : Set (ℝ × M)}
    (hFreeze : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (P : Λ → Range) (L : Λ →L[ℝ] Range) (hPD : HasFDerivAt P L a₀)
    (hPae : ∀ a, P a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z))
    {r R margin : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius) (hrS : r ≤ C.S.radius)
    (hrMargin : r ≤ margin) (hR : 0 < R)
    (hTube : ∀ z ∈ closedStrip, R ≤ |z.1| → ∀ v ∈ ball (0 : E) r,
      (z.2, T.tube ((stripParameter z.1, chordParameter z.2),v)) ∉ K) :
    Nonempty (CobordismFixedBoundaryNormedJointSection u C B a₀ P L K margin) := by
  let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
  obtain ⟨hU,hU₀,hUS,hDense,hBall,hStay⟩ :=
    fixedBoundary_normedJoint_geometry u C hr hrS hTube
  let Q : State × Λ → Range := fixedBoundary_normedJointMap u C B a₀ hG hD R
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ (univ : Set Λ)) :=
    (C.S.spatialRelativeSection_contDiffOn (Z := Jets) C.background C.U C.U_open a₀
      (C.supportedParameterizedPrincipal B) (C.supportedParameterizedZerothResidual B) hG hD R
      C.background_mem).mono (prod_mono hUS le_rfl)
  have hRef (q : ℝ × M) :
      (B a₀).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q :=
    hFreeze a₀ q (Or.inl rfl)
  have hRefQ (b : State) (hb : b ∈ U) : Q (b,a₀) = C.sectionMap b :=
    fixedBoundary_normedJointMap_reference u C B a₀ hG hD R hRef b (hUS hb)
  have hBase (z : Point) (hz : z ∈ closedStrip) :
      C.supportedParameterizedZerothResidual B (a₀,C.background z,0) = 0 := by
    rw [C.supportedParameterizedZerothResidual_eq_referenceAt B a₀ hRef, C.zerothResidual_eq]
    exact C.baseResidual_zero z hz
  have hSmall (b : State) (hb : b ∈ U) (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
      (hj : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
      (z : Point) (hz : z ∈ closedStrip) : ξ z ∈ ball (0 : E) r :=
    C.S.fullBoundedValue_smooth ξ b hξ hj hz ▸ hBall b hb z
  have hParamQ (a : Λ) : Q (0,a) = P a :=
    fixedBoundary_normedJointMap_parameter u C B a₀ hG hD R hBase P a (hZeroB a) (hPae a)
      (fun z hz ht ↦ fixedBoundary_normedJoint_frozen_on_window u C B a₀ hFreeze hrT hTube a z hz ht 0
        (mem_ball_self hr))
  have hState : HasFDerivAt (fun b : State ↦ Q (b,a₀)) C.linearization 0 := by
    apply C.section_hasFDerivAt_zero.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hU₀] with b hb
    exact hRefQ b hb
  have hUProduct : IsOpen (U ×ˢ (univ : Set Λ)) := hU.prod isOpen_univ
  have hV₀ : ((0 : State),a₀) ∈ U ×ˢ (univ : Set Λ) :=
    ⟨hU₀, mem_univ _⟩
  have hQN : U ×ˢ (univ : Set Λ) ∈ 𝓝 ((0 : State),a₀) :=
    hUProduct.mem_nhds hV₀
  have hQDiff : DifferentiableAt ℝ Q ((0 : State),a₀) :=
    (hQ.contDiffAt hQN).differentiableAt (by simp)
  have hParamDer : HasFDerivAt (fun a : Λ ↦ Q (0,a)) L a₀ :=
    hPD.congr_of_eventuallyEq (Eventually.of_forall hParamQ)
  have hDer : HasFDerivAt Q (C.linearization.coprod L) (0,a₀) :=
    fixedBoundary_normedJoint_hasFDerivAt_coprod (f := Q) (A := C.linearization) (B := L)
      a₀ hQDiff hState hParamDer
  have hCore (b : State) (hb : b ∈ U) (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
      (hj : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) (a : Λ) :
      Q (b,a) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • (C.S.frame b z) (stripResidual (B a) (C.S.map b) z) :=
    fixedBoundary_normedJointMap_smoothCore u C B a₀ hG hD R hBase a (hZeroB a) b (hUS hb)
      ξ hξ hj (fun z hz ↦ ball_subset_ball hrT (hSmall b hb ξ hξ hj z hz))
      (fun z hz ht ↦ fixedBoundary_normedJoint_frozen_on_window u C B a₀ hFreeze hrT hTube a z hz ht (ξ z)
        (hSmall b hb ξ hξ hj z (Ioo_subset_Icc_self hz)))
  exact ⟨{ radius := r
           radius_pos := hr
           radius_state := hrS
           radius_geometric := hrT
           radius_margin := hrMargin
           window := R
           window_pos := hR
           sectionMap := Q
           open_slice := hU
           zero_mem_slice := hU₀
           slice_subset_region := hUS
           dense_smooth_core := hDense
           actual_tail_avoids := hStay
           joint_smooth := hQ
           state_reference := hRefQ
           parameter_at_center := hParamQ
           joint_derivative := hDer
           actual_smooth_residual := hCore }⟩

/-- Attach the full joint section to an already verified actual normed
family and parameter derivative at this very same state's centre. -/
theorem exists_cobordismFixedBoundary_normedJointSection_at
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (B : Λ → StripData form) (a₀ : Λ) (hBH : ∀ a, (B a).hamiltonian = A.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hFreeze : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K)
    (P : Λ → Range) (L : Λ →L[ℝ] Range) (hPD : HasFDerivAt P L a₀)
    (hPae : ∀ a, P a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z))
    {margin : ℝ} (hMargin : 0 < margin) :
    Nonempty (CobordismFixedBoundaryNormedJointSection u C B a₀ P L K margin) := by
  obtain ⟨r, hr, hrT, hrS, R, hR, hTube⟩ :=
    exists_cobordismFixedBoundary_finiteTubeWindow_of_endFaces u T.tube T.radius_pos
      (lt_min C.S.radius_pos hMargin) T.tube_continuous T.center_eq hK hEnd
  obtain ⟨hG, hD⟩ := C.supportedParameterizedCoefficients_smooth B hBs
  have hZeroB (a : Λ) (t : ℝ) (x : M) : (B a).hamiltonian (t,x) = 0 := by
    rw [hBH a]
    exact hZero t x
  exact fixedBoundary_normedJoint_of_window u C B a₀ hG hD hZeroB hFreeze P L hPD hPae hr hrT
    (hrS.trans (min_le_left _ _)) (hrS.trans (min_le_right _ _)) hR hTube

end JainFirst.Pairwise
