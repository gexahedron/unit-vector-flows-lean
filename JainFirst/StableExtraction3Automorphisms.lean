module

public import JainFirst.StableExtraction3Cayley
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Disc automorphisms for the boundary rescaling

The rotated half-plane rescaling, composed with the fixed inverse Cayley map,
is a genuine automorphism of the closed disc. Its pole lies outside the closed
disc for every positive scale. Only the fixed inverse Cayley map omits `1`.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.StableExtraction

private def moebiusDisc (a : ℂ) (ha : ‖a‖ < 1) : Floer.DiscAutomorphism := by
  have hn : ‖-a‖ < 1 := by simpa using ha
  have hm (b : ℂ) (hb : ‖b‖ < 1) :
      MapsTo (blaschkeFactor b) Floer.closedDisc Floer.closedDisc :=
    fun z hz ↦ mem_closedBall_zero_iff.2
      (norm_blaschkeFactor_le_one hb.le (mem_closedBall_zero_iff.1 hz))
  have hc (b : ℂ) : ContinuousOn (blaschkeFactor b) Floer.closedDisc :=
    (analyticOnNhd_blaschkeFactor b).continuousOn
  have hi (b : ℂ) (hb : ‖b‖ < 1) :
      LeftInvOn (blaschkeFactor (-b)) (blaschkeFactor b) Floer.closedDisc := by
    have hn : ‖-b‖ < 1 := by simpa using hb
    have h : EqOn (blaschkeFactor (-b) ∘ blaschkeFactor b) id (ball 0 1) := by
      intro z hz
      simpa only [Function.comp_apply, id_eq, blaschkeFactor_of_norm_lt_one hb,
        blaschkeFactor_of_norm_lt_one hn] using
        leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hb hz
    have hcl : closure (ball (0 : ℂ) 1) = Floer.closedDisc := closure_ball _ one_ne_zero
    rw [← hcl]
    exact h.of_subset_closure (hcl.symm ▸ ((hc (-b)).comp (hc b) (hm b hb)))
      continuousOn_id subset_closure Subset.rfl
  exact
    { toFun := blaschkeFactor a
      invFun := blaschkeFactor (-a)
      inverse := ⟨hi a ha, by simpa only [neg_neg] using hi (-a) hn⟩
      interior := fun z hz ↦ mem_ball_zero_iff.2
        (norm_blaschkeFactor_lt_one ha (mem_ball_zero_iff.1 hz))
      interior_inv := fun z hz ↦ mem_ball_zero_iff.2
        (norm_blaschkeFactor_lt_one hn (mem_ball_zero_iff.1 hz))
      boundary := fun z hz ↦ mem_sphere_zero_iff_norm.2
        (norm_blaschkeFactor_eq_one ha.le (mem_sphere_zero_iff_norm.1 hz))
      boundary_inv := fun z hz ↦ mem_sphere_zero_iff_norm.2
        (norm_blaschkeFactor_eq_one hn.le (mem_sphere_zero_iff_norm.1 hz))
      continuous := hc a
      continuous_inv := hc (-a)
      holomorphic := (analyticOnNhd_blaschkeFactor a).differentiableOn.mono
        ball_subset_closedBall
      holomorphic_inv := (analyticOnNhd_blaschkeFactor (-a)).differentiableOn.mono
        ball_subset_closedBall }

private def rotationDisc (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Floer.DiscAutomorphism where
  toFun z := ζ * z
  invFun z := ζ⁻¹ * z
  inverse := by
    have hne : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ one_pos)
    constructor <;> intro z _ <;> simp [hne]
  interior := fun z hz ↦ mem_ball_zero_iff.2 (by
    simpa only [norm_mul, hζ, one_mul] using mem_ball_zero_iff.1 hz)
  interior_inv := fun z hz ↦ mem_ball_zero_iff.2 (by
    simpa only [norm_mul, norm_inv, hζ, inv_one, one_mul] using mem_ball_zero_iff.1 hz)
  boundary := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    simp only [norm_mul, hζ, mem_sphere_zero_iff_norm.1 hz, mul_one])
  boundary_inv := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    simp only [norm_mul, norm_inv, hζ, inv_one, mem_sphere_zero_iff_norm.1 hz, mul_one])
  continuous := (continuous_const.mul continuous_id).continuousOn
  continuous_inv := (continuous_const.mul continuous_id).continuousOn
  holomorphic := by intro z hz; fun_prop
  holomorphic_inv := by intro z hz; fun_prop

private theorem norm_rescalingCentre_lt_one {ε : ℝ} (hε : 0 < ε) :
    ‖(((1 - ε) / (1 + ε) : ℝ) : ℂ)‖ < 1 := by
  rw [norm_real, Real.norm_eq_abs, abs_lt]
  have hd : 0 < 1 + ε := by positivity
  constructor
  · rw [lt_div_iff₀ hd]
    linarith
  · rw [div_lt_iff₀ hd]
    linarith

/-- The closed-disc automorphism corresponding to a positive boundary scale and
a unit radial direction. Its source formula is `ζ * (a - z) / (1 - a*z)`,
where `a = (1-ε)/(1+ε)`. -/
def discRescalingAutomorphism (ζ : ℂ) (ε : ℝ) (hζ : ‖ζ‖ = 1) (hε : 0 < ε) :
    Floer.DiscAutomorphism :=
  (moebiusDisc (((1 - ε) / (1 + ε) : ℝ) : ℂ) (norm_rescalingCentre_lt_one hε)).trans
    (rotationDisc (-ζ) (by simpa using hζ))

/-- The explicit rational formula for the boundary-rescaling automorphism. -/
theorem discRescalingAutomorphism_apply (ζ : ℂ) (ε : ℝ) (hζ : ‖ζ‖ = 1)
    (hε : 0 < ε) (z : ℂ) :
    (discRescalingAutomorphism ζ ε hζ hε).toFun z =
      ζ * ((((1 - ε) / (1 + ε) : ℝ) : ℂ) - z) /
        (1 - (((1 - ε) / (1 + ε) : ℝ) : ℂ) * z) := by
  simp only [discRescalingAutomorphism, Floer.DiscAutomorphism.trans, moebiusDisc,
    rotationDisc, Function.comp_apply, blaschkeFactor_of_norm_lt_one
      (norm_rescalingCentre_lt_one hε), conj_ofReal]
  ring

/-- On the punctured closed disc the automorphism equals the half-plane rescaling
after the fixed inverse Cayley map. This identity transports the actual rescaled maps. -/
theorem discRescalingAutomorphism_eq_halfPlaneRescale
    (ζ : ℂ) (ε : ℝ) (hζ : ‖ζ‖ = 1) (hε : 0 < ε) {z : ℂ} (hz : z ≠ 1) :
    (discRescalingAutomorphism ζ ε hζ hε).toFun z =
      halfPlaneRescale ζ ε (I * (1 + z) / (1 - z)) := by
  rw [discRescalingAutomorphism_apply]
  have he : (1 : ℂ) + (ε : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + ε ≠ 0 by positivity)
  have hz₁ : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  simp only [halfPlaneRescale, ofReal_div, ofReal_sub, ofReal_add, ofReal_one]
  field_simp
  ring

end JainFirst.StableExtraction
