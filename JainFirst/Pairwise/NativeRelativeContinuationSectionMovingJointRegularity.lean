module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsInterior
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalGeometry
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.BlockF2TraceBound

/-!
# Regularity of a native weak zero in the moving chart

Use smoothness of the geometric coefficients in the actual chart at the
candidate neck. This needs only the weak equation on the completion.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Native.StripAnalysis NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4) (hx : x ∈ S.region)
  (D : ContinuationData form) (hω : form.IsNondegenerate)

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
  (hδ : 0 ≤ δ)
  (hEq : ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue x z
    SpatialStripTube.coordinateWeakDerivative x z (1, 0) +
      S.continuationPrincipalInFrame D z ξ
        (SpatialStripTube.coordinateWeakDerivative x z (0, 1)) +
      S.continuationZerothResidualInFrame D z ξ = 0)

omit [I.Boundaryless] in
include hδ hEq in
/-- The weak equation is in the actual tube, without a smoothness
assumption on the weighted state. -/
theorem movingRelative_weak :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ S.continuationPrincipalInFrame D (z.re,z.im) v)
      (fun z v ↦ -S.continuationZerothResidualInFrame D (z.re,z.im) v)
      (fun z ↦ S.fullBoundedValue x (z.re,z.im)) := by
  apply isWeakCauchyRiemannOn_complexClosedStrip (S.fullBoundedValue x)
    (SpatialStripTube.coordinateWeakDerivative x)
    (fun z v ↦ S.continuationPrincipalInFrame D z v)
    (fun z v ↦ -S.continuationZerothResidualInFrame D z v)
    (S.fullBoundedValue x).continuous.continuousOn
    (S.fullBoundedValue_memLp hδ x)
    (SpatialStripTube.coordinateWeakDerivative_memLp hδ x)
    (S.fullBoundedValue_hasWeakFDeriv hδ x)
  filter_upwards [hEq] with z hz
  exact eq_neg_of_add_eq_zero_left hz

include hx i hω hδ hEq in
/-- Interior smoothness in physical coordinates at this parameter. -/
theorem movingRelative_interior :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.openStrip := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ Floer.openStrip},
    isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × E) := (Ω : Set ℂ) ×ˢ ball 0 S.radius
  let feature (p : ℂ × E) : Point × E := (e p.1,p.2)
  have hc : ContDiff ℝ ∞ feature :=
    (e.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo feature V S.continuationInteriorRegion := fun _ h ↦ h
  obtain ⟨hJ,hZ⟩ := S.contDiffOn_continuationCoefficients i D hω
  have hg : ∀ z ∈ (Ω : Set ℂ), (z,S.fullBoundedValue x (z.re,z.im)) ∈ V :=
    fun z hz ↦ ⟨hz,S.value_ball hx (closedStripValuePoint (z.re,z.im))⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      S.continuationPrincipalInFrame D (z.re,z.im) (S.fullBoundedValue x (z.re,z.im)) *
        S.continuationPrincipalInFrame D (z.re,z.im) (S.fullBoundedValue x (z.re,z.im)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact S.continuationPrincipalInFrame_mul_self D _ (hg z hz).2
  have hweak := (movingRelative_weak S x D hδ hEq).mono
    (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞
      (fun z : ℂ ↦ S.fullBoundedValue x (z.re,z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ S.continuationPrincipalInFrame D (z.re,z.im) v)
      (η := fun z v ↦ -S.continuationZerothResidualInFrame D (z.re,z.im) v)
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hJ.comp hc.contDiffOn hm)
      (hZ.comp hc.contDiffOn hm).neg hg hJ2 hweak
  have hback : MapsTo e.symm Floer.openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ Floer.openStrip
    simpa only [e.apply_symm_apply] using hw
  have hp := hc.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞
    (fun w ↦ S.fullBoundedValue x (e (e.symm w))) Floer.openStrip at hp
  have hval : ContDiffOn ℝ ∞ (S.fullBoundedValue x : Point → E) Floer.openStrip := by
    simpa only [e.apply_symm_apply] using hp
  have htube := S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hval).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue x w)) Floer.openStrip
      (Floer.closedStrip ×ˢ ball (0 : E) S.radius) from fun w hw ↦
        ⟨Ioo_subset_Icc_self hw, S.value_ball hx (closedStripValuePoint w)⟩)
  apply htube.congr
  intro w hw
  change stripMap (S.map x) w = S.tube (w, S.fullBoundedValue x w)
  rw [S.stripMap_eq_tube hx (Ioo_subset_Icc_self hw), S.fullBoundedValue_apply]
  exact congrArg (fun a ↦ S.tube (w, S.value x a))
    (Subtype.ext (closedStripValuePoint_coe (Ioo_subset_Icc_self hw))).symm


variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]


include hx i hω hδ hEq in
/-- The same equation is regular up to the moving and fixed boundaries. -/
theorem movingRelative_smooth
    (g : ℝ × N₀ → M) (hg : ContMDiff (𝓘(ℝ).prod I₀) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
      (ModelWithCorners.prod Ic I) ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s,p)))
    (j₁ : SmoothEmbedding I₁ I ∞ N₁ M) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hSides : ∀ s, S.map x (stripParameter s, chordStart) ∈ range (fun p ↦ g (s,p)) ∧
      S.map x (stripParameter s, chordFinish) ∈ range j₁)
    : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip := by
  exact movingRelative_physicalSmooth_closedStrip S x hx D hω
    (S.continuationPrincipalInFrame D) (S.continuationZerothResidualInFrame D)
    (fun _ _ _ _ ↦ ⟨rfl,rfl⟩) (movingRelative_weak S x D hδ hEq)
    g hg hEmb hLag j₁ hj₁ hSides (movingRelative_interior S x hx D hω i hδ hEq)

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
