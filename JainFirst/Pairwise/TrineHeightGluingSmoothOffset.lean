module

public import JainFirst.Pairwise.TrineHeightGluingSmoothParameterReadout
public import JainFirst.Pairwise.TrineHeightGluingParameterOffset
import all JainFirst.Pairwise.TrineHeightGluingParameterOffset
import all JainFirst.Pairwise.TrineHeightGluingInverse
import all JainFirst.Pairwise.TrineHeightGluingNonlinearTube

/-!
# Infinite differentiability of the original weighted gluing offset

The retained weighted residual is smooth in neck length on a produced
long-neck ray. The proof uses the fixed unit-neck support and native
smoothness on compact windows. The weight, inverse family, component
representatives, coefficient domains and physical residual are unchanged.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Target" => (StripLp (E := Fibre) 4)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background

attribute [local irreducible] TrineHeightGluingInverseFamily.parameterResidual
  trineSpatialGluingWholeBackground trineHeightGluingParameterBackground
  trineSpatialGluingParameterWholeBackground spatialGluingParameterClosedTranslate

/-- The original weighted offset, with its original weight and target,
is infinitely differentiable on a produced open long-neck ray. -/
theorem TrineHeightGluingInverseFamily.exists_contDiff_parameterOffset_ray :
    ∃ ℓ₀ : ℝ, ContDiffOn ℝ ∞ (I.parameterOffset L R ψ B) (Ioi ℓ₀) := by
  obtain ⟨a,_,hR⟩ := I.exists_contDiff_parameterWindowReadout_ray L R ψ B
  have hr : 0 < 2 * I.whole_data.radius := mul_pos (by norm_num) I.whole_data.radius_pos
  have hZero : (0 : Point →ᵇ Fibre) ∈ ball 0 (2 * I.whole_data.radius) := mem_ball_self hr
  have hR₀ : ContDiffOn ℝ ∞ (fun ℓ : ℝ ↦
      spatialGluingSmoothParameterWindowRestrict (I.parameterResidual L R ψ B ℓ 0)) (Ioi a) :=
    hR.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h ↦ ⟨h,hZero⟩)
  have hS : ContDiffOn ℝ ∞ (fun ℓ : ℝ ↦
      spatialGluingParameterOffsetMap (E := Fibre) δ
        (spatialGluingSmoothParameterWindowExtend
          (spatialGluingSmoothParameterWindowRestrict (I.parameterResidual L R ψ B ℓ 0)))) (Ioi a) :=
    (spatialGluingParameterOffsetMap (E := Fibre) δ).contDiff.comp_contDiffOn
      ((spatialGluingSmoothParameterWindowExtend («F» := Fibre)).contDiff.comp_contDiffOn hR₀)
  refine ⟨a,hS.congr ?_⟩
  intro ℓ _
  exact (spatialGluingParameterOffsetMap_window δ (I.parameterResidual L R ψ B ℓ 0)).symm

/-- Infinite differentiability and the literal physical readback hold
on one produced ray for the same retained inverse family. No additional
parameter smoothness or higher-jet tail estimate is assumed. -/
theorem TrineHeightGluingInverseFamily.exists_smooth_parameterOffset_ray :
    ∃ ℓ₀ : ℝ,
      ContDiffOn ℝ ∞ (I.parameterOffset L R ψ B) (Ioi ℓ₀) ∧
      ∀ ℓ > ℓ₀,
        (I.parameterOffset L R ψ B ℓ : Point → Fibre) =ᵐ[μ]
          fun z ↦ Real.exp (δ * |z.1|) • F (background ℓ z,0) := by
  obtain ⟨a,ha⟩ := I.exists_contDiff_parameterOffset_ray L R ψ B
  obtain ⟨b,hb⟩ := eventually_atTop.1 (I.eventually_parameterReadout_exact L R ψ B)
  obtain ⟨c,hc⟩ := eventually_atTop.1 I.eventual_inverse
  let d := max a (max b c)
  refine ⟨d,ha.mono (fun _ hℓ ↦ lt_of_le_of_lt (le_max_left a (max b c)) hℓ),?_⟩
  intro ℓ hℓ
  have hbℓ : b ≤ ℓ := (le_max_left b c).trans ((le_max_right a (max b c)).trans hℓ.le)
  have hcℓ : c ≤ ℓ := (le_max_right b c).trans ((le_max_right a (max b c)).trans hℓ.le)
  have hr : 0 < 2 * I.whole_data.radius := mul_pos (by norm_num) I.whole_data.radius_pos
  obtain ⟨Z⟩ := (hc ℓ hcℓ).1
  have hRead (z : Point) (hz : z ∈ Floer.closedStrip) :
      I.parameterResidual L R ψ B ℓ 0 z = F (background ℓ z,0) := by
    have h := (hb ℓ hbℓ 0 (by simpa only [norm_zero] using hr) z hz).2
    simpa only [FunLike.coe_zero,Pi.zero_apply] using h
  have hSupport : ∀ z ∈ Floer.openStrip, z ∉ chordPreglueWindow →
      I.parameterResidual L R ψ B ℓ 0 z = 0 := by
    intro z hz hOuter
    rw [hRead z (Ioo_subset_Icc_self hz),
      (Z.coefficients_exact z hz 0 (mem_ball_self Z.tube.radius_pos)).2]
    exact trineSpatial_pairZeroth_zero_off_neck Z.tube D L.representative R.representative ψ ℓ
      Z.map_zero hz hOuter
  have hExact := spatialGluingParameterOffsetMap_ae_of_support (E := Fibre) δ
    (I.parameterResidual L R ψ B ℓ 0) hSupport
  filter_upwards [hExact,Floer.openStrip_ae] with z hz hzS
  exact hz.trans (congrArg (fun w : Fibre ↦ Real.exp (δ * |z.1|) • w)
    (hRead z (Ioo_subset_Icc_self hzS)))

end JainFirst.Pairwise.TrineAmbient
