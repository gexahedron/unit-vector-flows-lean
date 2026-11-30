module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.StripGluingNewton
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.StripSpatialSection
import all JainFirst.StripGluingQuasilinear

/-! Quantitative remainder estimates in the actual native raw-jet norm. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.StripGluing JainFirst.StripGluing.Nonlinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

local notation "B" => fiberHadamardFactor F
local notation "S" => T.spatialSection background U hU G F hG hF
local notation "D" => T.spatialLinearization background U hU G F hG hF

theorem spatialSection_factored_ae (hbackground : background ∈ boundedCompositionDomain U)
    (x : W) (hx : x ∈ T.region) :
    S x =ᵐ[ν] fun z ↦ (x.val z).2.1 + G (background z,T.fullBoundedValue x z) (x.val z).2.2 +
      B (background z,T.fullBoundedValue x z) (x.val z).1 := by
  have h := stripSpatialSection_ae δ planes 4
    (fiberFeatureBackground (V := E) background) (fiberFeatureReader (Z := Z) T.fullBoundedValue)
    G B (U ×ˢ ball 0 T.radius) hG.continuousOn (T.spatialHadamard_smooth U hU F hF).continuousOn
    x (T.spatialFeatures_mem_domain background U hbackground hx)
  simpa only [spatialSection,fiberFeatureBackground_apply,fiberFeatureReader_apply,Prod.mk_add_mk,add_zero,zero_add] using h

theorem spatialLinearization_factored_ae (hbackground : background ∈ boundedCompositionDomain U)
    (x : W) :
    D x =ᵐ[ν] fun z ↦ (x.val z).2.1 + G (background z,0) (x.val z).2.2 + B (background z,0) (x.val z).1 := by
  have h := stripSpatialLinearization_ae δ planes 4
    (fiberFeatureBackground (V := E) background) G B (U ×ˢ ball 0 T.radius) hG.continuousOn
    (T.spatialHadamard_smooth U hU F hF).continuousOn
    (fiberFeatureBackground_mem_domain (V := E) background hbackground T.radius_pos) x
  simpa only [spatialLinearization,fiberFeatureBackground_apply] using h

/-- The quadratic difference in the original source/target norms follows
from uniform fibre Lipschitz bounds on the two actual coefficients. -/
theorem norm_spatialRemainder_sub_le
    (hbackground : background ∈ boundedCompositionDomain U) {r C K : ℝ}
    (hReg : closedBall (0 : W) r ⊆ T.region) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hValue : ‖T.fullBoundedValue‖ ≤ C)
    (hLipschitz : ∀ z : Point, ∀ u v : E, u ∈ ball (0 : E) T.radius → v ∈ ball (0 : E) T.radius →
      ‖G (background z,u)-G (background z,v)‖ ≤ K*‖u-v‖ ∧
      ‖B (background z,u)-B (background z,v)‖ ≤ K*‖u-v‖)
    (x y : W) (hx : x ∈ closedBall (0 : W) r) (hy : y ∈ closedBall (0 : W) r) :
    ‖remainder S D x-remainder S D y‖ ≤ 2*K*C*(‖x‖+‖y‖)*‖x-y‖ := by
  let a := S x - S y - D (x-y)
  have hA : remainder S D x-remainder S D y = a := by
    unfold remainder a
    rw [map_sub]
    abel
  rw [hA]
  have hV (q : W) (z : Point) : ‖T.fullBoundedValue q z‖ ≤ C*‖q‖ :=
    ((T.fullBoundedValue q).norm_coe_le_norm z).trans ((T.fullBoundedValue.le_opNorm q).trans
      (mul_le_mul_of_nonneg_right hValue (norm_nonneg q)))
  have hVD (z : Point) : ‖T.fullBoundedValue x z-T.fullBoundedValue y z‖ ≤ C*‖x-y‖ := by
    have h := hV (x-y) z
    rwa [map_sub,sub_apply] at h
  have hAE : ∀ᵐ z ∂ν, ‖a z‖ ≤
      (2*K*C*‖x‖)*‖(x-y).val z‖ + (2*K*C*‖x-y‖)*‖y.val z‖ + 0*‖y.val z‖ := by
    filter_upwards [Lp.coeFn_sub (S x-S y) (D (x-y)),Lp.coeFn_sub (S x) (S y),
      T.spatialSection_factored_ae background U hU G F hG hF hbackground x (hReg hx),
      T.spatialSection_factored_ae background U hU G F hG hF hbackground y (hReg hy),
      T.spatialLinearization_factored_ae background U hU G F hG hF hbackground (x-y),
      Lp.coeFn_sub x.val y.val] with z ha hxy hX hY hD hJ
    let g (u : E) := G (background z,u)
    let f (u : E) := B (background z,u)
    let u := T.fullBoundedValue x z
    let v := T.fullBoundedValue y z
    have hu : u ∈ ball 0 T.radius := by
      rw [show u = T.fullBoundedValue x z from rfl,T.fullBoundedValue_apply]
      exact T.value_ball (hReg hx) _
    have hv : v ∈ ball 0 T.radius := by
      rw [show v = T.fullBoundedValue y z from rfl,T.fullBoundedValue_apply]
      exact T.value_ball (hReg hy) _
    let j := (x-y).val z
    let q := y.val z
    have hj : j = x.val z-q := by
      change (x.val-y.val) z = _
      rw [hJ,Pi.sub_apply]
    have hRead : a z = (g u-g 0) j.2.2 + (f u-f 0) j.1 +
        ((g u-g v) q.2.2 + (f u-f v) q.1) := by
      change ((S x-S y)-D (x-y)) z = _
      rw [ha,Pi.sub_apply,hxy,Pi.sub_apply,hX,hY,hD]
      change _ - _ - (j.2.1 + g 0 j.2.2 + f 0 j.1) = _
      rw [hj]
      simp only [sub_apply,map_sub,Prod.fst_sub,Prod.snd_sub]
      abel
    have htr (l : E →L[ℝ] E) (h : ‖l‖ ≤ K*C*‖x‖) (q₀ : E) (hq : ‖q₀‖ ≤ ‖j‖) :
        ‖l q₀‖ ≤ (K*C*‖x‖)*‖j‖ :=
      (l.le_opNorm q₀).trans (mul_le_mul h hq (norm_nonneg _) (by positivity))
    have htr' (l : E →L[ℝ] E) (h : ‖l‖ ≤ K*C*‖x-y‖) (q₀ : E) (hq : ‖q₀‖ ≤ ‖q‖) :
        ‖l q₀‖ ≤ (K*C*‖x-y‖)*‖q‖ :=
      (l.le_opNorm q₀).trans (mul_le_mul h hq (norm_nonneg _) (by positivity))
    have hB₀ := hLipschitz z u 0 hu (mem_ball_self T.radius_pos)
    have hB₁ := hLipschitz z u v hu hv
    have hK₀ : K*‖u-0‖ ≤ K*C*‖x‖ := by
      rw [sub_zero,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hV x z) hK
    have hK₁ : K*‖u-v‖ ≤ K*C*‖x-y‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hVD z) hK
    rw [hRead]
    apply (norm_add_le _ _).trans
    have h₀ := (norm_add_le _ _).trans (add_le_add
      (htr _ (hB₀.1.trans hK₀) j.2.2 ((norm_snd_le j.2).trans (norm_snd_le j)))
      (htr _ (hB₀.2.trans hK₀) j.1 (norm_fst_le j)))
    have h₁ := (norm_add_le _ _).trans (add_le_add
      (htr' _ (hB₁.1.trans hK₁) q.2.2 ((norm_snd_le q.2).trans (norm_snd_le q)))
      (htr' _ (hB₁.2.trans hK₁) q.1 (norm_fst_le q)))
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  have h := norm_le_three_of_ae_norm_le (f := a) (g := (x-y).val) (h := y.val) (k := y.val)
    (a := 2*K*C*‖x‖) (b := 2*K*C*‖x-y‖) (c := 0) (by positivity) (by positivity) le_rfl hAE
  change ‖a‖ ≤ 2*K*C*‖x‖*‖x-y‖ + 2*K*C*‖x-y‖*‖y‖ + 0*‖y‖ at h
  exact h.trans_eq (by ring)

end JainFirst.NativeInterface.V2.SpatialStripTube
