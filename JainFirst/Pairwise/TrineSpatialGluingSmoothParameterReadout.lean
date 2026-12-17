module

public import JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground
import all JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Analysis.RelativeJetSection

/-! Smooth compact-neck superposition on the original bounded source ball. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "K" => spatialGluingParameterOffsetWindow
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {A X Y Z : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The pointwise pairing used by the retained coefficient operator is
bounded linear in its pair of fields. -/
def spatialGluingSmoothParameterPair :
    ((A →ᵇ X) × (A →ᵇ Y)) →L[ℝ] (A →ᵇ (X × Y)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ spatialGluingParameterPair p.1 p.2
      map_add' := fun _ _ ↦ by ext a <;> rfl
      map_smul' := fun _ _ ↦ by ext a <;> rfl }
    1 (fun p ↦ by
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg p)).mpr
      intro a
      exact max_le_max (p.1.norm_coe_le_norm a) (p.2.norm_coe_le_norm a))

/-- Smooth finite-dimensional coefficients and a smooth bounded
background give joint smoothness on the unchanged bounded source ball. -/
theorem contDiffOn_spatialGluingSmoothParameterReadout
    [ProperSpace X] [ProperSpace Y]
    (C : X × Y → Z) {U : Set X} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (U ×ˢ ball 0 r))
    (b : ℝ → A →ᵇ X) (hb : ContDiff ℝ ∞ b) (J : Set ℝ)
    (hJ : ∀ a ∈ J, b a ∈ boundedCompositionDomain U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (A →ᵇ Y) ↦
      boundedOpenComposition C (U ×ˢ ball 0 r) hC.continuousOn
        (spatialGluingParameterPair (b p.1) p.2)) (J ×ˢ ball 0 r) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × (A →ᵇ Y) ↦
      spatialGluingParameterPair (b p.1) p.2) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := (A →ᵇ X) × (A →ᵇ Y)) (F := A →ᵇ (X × Y))
      (spatialGluingSmoothParameterPair (A := A) (X := X) (Y := Y))).comp
        ((hb.comp contDiff_fst).prodMk contDiff_snd)
  exact (contDiffOn_boundedOpenComposition (hU.prod isOpen_ball) hC).comp
    hp.contDiffOn (fun p hp ↦ spatialGluingParameterPair_mem_domain (hJ p.1 hp.1) hp.2)

/-- Restriction to the fixed unit neck is a bounded linear map. -/
def spatialGluingSmoothParameterWindowRestrict : (Point →ᵇ X) →L[ℝ] C(K,X) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun z ↦ f z,f.continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun z ↦ f.norm_coe_le_norm z))

@[simp] theorem spatialGluingSmoothParameterWindowRestrict_apply (f : Point →ᵇ X) (z : K) :
    spatialGluingSmoothParameterWindowRestrict f z = f z := rfl

/-- The original weighted inclusion only depends on the values in its
fixed unit-neck support. -/
theorem spatialGluingParameterOffsetMap_eq_of_eqOn (δ : ℝ) (f g : Point →ᵇ X)
    (h : EqOn f g K) :
    spatialGluingParameterOffsetMap δ f = spatialGluingParameterOffsetMap δ g := by
  apply Lp.ext
  filter_upwards [spatialGluingParameterOffsetMap_ae δ f,
    spatialGluingParameterOffsetMap_ae δ g] with z hf hg
  rw [hf,hg]
  by_cases hz : z ∈ K
  · rw [h hz]
  · rw [indicator_of_notMem hz,zero_smul,zero_smul]

/-- Restriction and fixed extension preserve the original weighted target
exactly, since the weight vanishes outside the same window. -/
theorem spatialGluingParameterOffsetMap_window (δ : ℝ) (f : Point →ᵇ X) :
    spatialGluingParameterOffsetMap δ
      (spatialGluingSmoothParameterWindowExtend (spatialGluingSmoothParameterWindowRestrict f)) =
      spatialGluingParameterOffsetMap δ f := by
  apply spatialGluingParameterOffsetMap_eq_of_eqOn
  intro z hz
  change f (spatialGluingSmoothParameterWindowClip z : Point) = f z
  rw [spatialGluingSmoothParameterWindowClip_eq hz]

end JainFirst.Floer.V4
