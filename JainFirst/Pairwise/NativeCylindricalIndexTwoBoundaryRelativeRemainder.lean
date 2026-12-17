module

public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.SubBall
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! A relative nonlinear remainder bound using the actual unweighted
value, even if the global weighted jet norm is not assumed small. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.StripGluing JainFirst.Unconditional.StageGluing.Nonlinear.Estimate

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance relativeValueFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

theorem norm_spatialRemainder_le_physicalValue
    (Tsp : SpatialStripTube I (M := M) δ planes)
    (β : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hg : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 Tsp.radius))
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Tsp.radius))
    (hβ : β ∈ boundedCompositionDomain U)
    {r K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ z x y, x ∈ ball (0 : E) r → y ∈ ball 0 r →
      ‖G (β z,x)-G (β z,y)‖ ≤ K*‖x-y‖ ∧
      ‖fiberHadamardFactor F (β z,x)-fiberHadamardFactor F (β z,y)‖ ≤ K*‖x-y‖)
    (y : StripW1p δ planes 4) (hy : y ∈ Tsp.region)
    (hySmall : ‖(Tsp.fullBoundedValue y : Point →ᵇ E)‖ < r) :
    ‖remainder (Tsp.spatialSection β U hU G F hg hf)
      (Tsp.spatialLinearization β U hU G F hg hf) y‖ ≤
        (2*K)*‖(Tsp.fullBoundedValue y : Point →ᵇ E)‖*‖y‖ := by
  let Sec := Tsp.spatialSection β U hU G F hg hf
  let Lin := Tsp.spatialLinearization β U hU G F hg hf
  change ‖remainder Sec Lin y‖ ≤ (2*K)*‖(Tsp.fullBoundedValue y : Point →ᵇ E)‖*‖y‖
  have hS0 : Sec 0 = 0 := Tsp.spatialSection_zero β U hU G F hg hf
  have hAE : ∀ᵐ z ∂ν, ‖remainder Sec Lin y z‖ ≤
      ((2*K)*‖(Tsp.fullBoundedValue y : Point →ᵇ E)‖)*‖(y : Lp (E × E × E) 4 ν) z‖ := by
    have hRem0 : remainder Sec Lin y = Sec y - Lin y := by
      unfold remainder
      rw [hS0,sub_zero]
    rw [hRem0]
    filter_upwards [Lp.coeFn_sub (Sec y) (Lin y),
      Tsp.spatialSection_factored_ae β U hU G F hg hf hβ y hy,
      Tsp.spatialLinearization_factored_ae β U hU G F hg hf hβ y]
      with z hSub hX hD₀
    rw [hSub,Pi.sub_apply,hX,hD₀]
    let ξ := Tsp.fullBoundedValue y z
    let j := y.val z
    have hξle : ‖ξ‖ ≤ ‖(Tsp.fullBoundedValue y : Point →ᵇ E)‖ := (Tsp.fullBoundedValue y).norm_coe_le_norm z
    have hξball : ξ ∈ ball (0 : E) (r) := mem_ball_zero_iff.mpr (hξle.trans_lt hySmall)
    have h0ball : (0 : E) ∈ ball 0 (r) := by
      exact mem_ball_self ((norm_nonneg (Tsp.fullBoundedValue y)).trans_lt hySmall)
    obtain ⟨hG₀,hF₀⟩ := hLip z ξ 0 hξball h0ball
    rw [sub_zero] at hG₀ hF₀
    have hSplit : j.2.1 + G (β z,ξ) j.2.2 + fiberHadamardFactor F (β z,ξ) j.1 -
        (j.2.1 + G (β z,0) j.2.2 + fiberHadamardFactor F (β z,0) j.1) =
        (G (β z,ξ)-G (β z,0)) j.2.2 +
          (fiberHadamardFactor F (β z,ξ)-fiberHadamardFactor F (β z,0)) j.1 := by
      simp only [sub_apply]
      abel
    rw [hSplit]
    have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
    have hj₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
    have hKξ : K*‖ξ‖ ≤ K*‖(Tsp.fullBoundedValue y : Point →ᵇ E)‖ := mul_le_mul_of_nonneg_left hξle hK
    have hG' := ((G (β z,ξ)-G (β z,0)).le_opNorm j.2.2).trans
      (mul_le_mul (hG₀.trans hKξ) hj₂ (norm_nonneg _) (by positivity))
    have hF' := ((fiberHadamardFactor F (β z,ξ)-fiberHadamardFactor F (β z,0)).le_opNorm j.1).trans
      (mul_le_mul (hF₀.trans hKξ) hj₁ (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add hG' hF').trans_eq ?_)
    ring
  exact Lp.norm_le_mul_norm_of_ae_le_mul hAE

local notation "Dom" => (StripW1p δ planes 4)
local notation "Target" => (StripLp (E := E) 4)

/-- The literal original residual and the smooth-coefficient section are
the same L4 map on the original tube whenever their actual displaced
coefficients are the same. In particular the offset is not a new choice. -/
theorem eqOn_restoredOffset_of_actualCoefficients
    (Tsp : SpatialStripTube I (M := M) δ planes)
    (β : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hg : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 Tsp.radius))
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Tsp.radius))
    (hβ : β ∈ boundedCompositionDomain U)
    (J : Point → E → E →L[ℝ] E) (Q : Point → E → E)
    (E₀ : Dom → Target) (offset : Target) (hZero : E₀ 0 = offset)
    (h0 : (0 : Dom) ∈ Tsp.region)
    (hState : ∀ x ∈ Tsp.region, E₀ x =ᵐ[ν] fun z ↦
      (x.val z).2.1 + J z (Tsp.fullBoundedValue x z) (x.val z).2.2 +
        Real.exp (δ*|z.1|) • Q z (Tsp.fullBoundedValue x z))
    (hStitch : ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) Tsp.radius,
      G (β z,v) = J z v ∧ F (β z,v) = Q z v) :
    EqOn E₀ (Tsp.spatialOffsetSection β U hU G F hg hf offset) Tsp.region := by
  let Eqn := Tsp.spatialOffsetSection β U hU G F hg hf offset
  have hOffset : (offset : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (β z,0) := by
    have h := hState 0 h0
    rw [hZero] at h
    have hz0 : (((0 : Dom).val : Point → E × E × E)) =ᵐ[ν] 0 := Lp.coeFn_zero (E × E × E) 4 ν
    filter_upwards [h,hz0,openStrip_ae] with z hz hRaw hzS
    have hF := (hStitch z hzS 0 (mem_ball_self (x := (0 : E)) Tsp.radius_pos)).2
    have hV0 : Tsp.fullBoundedValue (0 : Dom) z = 0 := by
      simp only [map_zero, FunLike.coe_zero, Pi.zero_apply]
    rw [hz,hRaw,Pi.zero_apply,hV0,← hF]
    simp
  intro x hx
  apply Lp.ext
  have hm := Tsp.spatialOffsetSection_ae β U hU G F hg hf offset hOffset hβ x hx
  filter_upwards [hState x hx,hm,openStrip_ae] with z hBody hModel hz
  have hValue : Tsp.fullBoundedValue x z ∈ ball 0 Tsp.radius := by
    rw [Tsp.fullBoundedValue_apply]
    exact Tsp.value_ball hx _
  have hs := hStitch z hz _ hValue
  change E₀ x z = Eqn x z
  rw [hBody,hModel,hs.1,hs.2]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.norm_spatialRemainder_le_physicalValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.norm_spatialRemainder_le_physicalValue
/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eqOn_restoredOffset_of_actualCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eqOn_restoredOffset_of_actualCoefficients
