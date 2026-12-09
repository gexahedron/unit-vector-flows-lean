module

public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import JainFirst.Floer.PlanarGraphContinuation
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import all JainFirst.Pairwise.CobordismFixedBoundaryCarriers
import all Mathlib.Basic.Real.Basic

/-!
# Constructed equal-tail planar test profiles

The two graphs are selected from a positive horizontal end threshold `C` and a
positive height `H`. Their transitions lie on opposite sides of the central
strip. No test profile, level inverse, or desired isotopy is an input.

The attachment to the actual cylindrical trace is in
`NativeCylindricalTestConfiguration`. This module does not select compatible
Floer data or prove nonlinear moduli-space assertions.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false

/-- A descending smooth step from the upper height `H` to the lower height `-H`.
Its transition interval is exactly `(a,a+1)`. -/
def cylindricalTestProfile (H a x : ℝ) : ℝ :=
  H - 2 * H * Real.smoothTransition (x - a)

theorem contDiff_cylindricalTestProfile (H a : ℝ) :
    ContDiff ℝ ∞ (cylindricalTestProfile H a) :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem cylindricalTestProfile_left (H a : ℝ) {x : ℝ} (hx : x ≤ a) :
    cylindricalTestProfile H a x = H := by
  simp [cylindricalTestProfile,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

theorem cylindricalTestProfile_right (H a : ℝ) {x : ℝ} (hx : a + 1 ≤ x) :
    cylindricalTestProfile H a x = -H := by
  rw [cylindricalTestProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem cylindricalTestProfile_bounds {H : ℝ} (hH : 0 ≤ H) (a x : ℝ) :
    -H ≤ cylindricalTestProfile H a x ∧ cylindricalTestProfile H a x ≤ H := by
  have h₀ := Real.smoothTransition.nonneg (x - a)
  have h₁ := Real.smoothTransition.le_one (x - a)
  dsimp [cylindricalTestProfile]
  constructor <;> nlinarith

/-- The transition is genuinely increasing at every interior point; plateau
monotonicity alone would not prove transverse or unique crossings. -/
theorem cylindricalTestTransition_deriv_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition x := by
  have ha := expNegInvGlue.pos_of_pos hx.1
  have hb := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith [hx.2])
  have hda : 0 < x⁻¹ ^ 2 * expNegInvGlue x :=
    mul_pos (sq_pos_of_pos (inv_pos.mpr hx.1)) ha
  have hdb : 0 < (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) :=
    mul_pos (sq_pos_of_pos (inv_pos.mpr (by linarith [hx.2]))) hb
  have hg := (expNegInvGlue.hasDerivAt (1 - x)).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  have hd := (expNegInvGlue.hasDerivAt x).div
    ((expNegInvGlue.hasDerivAt x).add hg)
    (Real.smoothTransition.pos_denom x).ne'
  change HasDerivAt Real.smoothTransition _ x at hd
  rw [hd.deriv]
  apply div_pos _ (sq_pos_of_pos (Real.smoothTransition.pos_denom x))
  simp only [Pi.add_apply, Function.comp_apply]
  nlinarith [mul_pos hda hb, mul_pos ha hdb]

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_cylindricalTestProfile (H a x : ℝ) :
    HasDerivAt (cylindricalTestProfile H a)
      (-(2 * H * deriv Real.smoothTransition (x - a))) x := by
  have hχ : HasDerivAt (fun y : ℝ ↦ Real.smoothTransition (y - a))
      (deriv Real.smoothTransition (x - a)) x := by
    convert! (((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero (x - a)).hasDerivAt).comp x ((hasDerivAt_id x).sub_const a) using 1;
      simp only [mul_one]
  convert! (hasDerivAt_const x H).sub (hχ.const_mul (2 * H)) using 1;
    simp only [zero_sub]

theorem cylindricalTestProfile_deriv_neg {H a x : ℝ} (hH : 0 < H)
    (hx : x ∈ Ioo a (a + 1)) : deriv (cylindricalTestProfile H a) x < 0 := by
  rw [(hasDerivAt_cylindricalTestProfile H a x).deriv]
  exact neg_neg_of_pos (mul_pos (by positivity)
    (cylindricalTestTransition_deriv_pos ⟨by linarith [hx.1], by linarith [hx.2]⟩))

theorem cylindricalTestProfile_strictAntiOn {H : ℝ} (hH : 0 < H) (a : ℝ) :
    StrictAntiOn (cylindricalTestProfile H a) (Ioo a (a + 1)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo a (a + 1))
    (contDiff_cylindricalTestProfile H a).continuous.continuousOn
  intro x hx
  exact cylindricalTestProfile_deriv_neg hH (interior_subset hx)

theorem cylindricalTestProfile_level_mem {H a y x : ℝ}
    (hy : -H < y ∧ y < H) (hx : cylindricalTestProfile H a x = y) :
    x ∈ Ioo a (a + 1) := by
  constructor
  · by_contra hn
    rw [cylindricalTestProfile_left H a (le_of_not_gt hn)] at hx
    linarith [hy.2]
  · by_contra hn
    rw [cylindricalTestProfile_right H a (le_of_not_gt hn)] at hx
    linarith [hy.1]

/-- Every height strictly between the two tails has exactly one crossing.
The crossing is constructed by the intermediate value theorem. -/
theorem existsUnique_cylindricalTestProfile_level {H : ℝ} (hH : 0 < H)
    (a y : ℝ) (hy : -H < y ∧ y < H) :
    ∃! x : ℝ, cylindricalTestProfile H a x = y := by
  have hl := cylindricalTestProfile_left H a (x := a) le_rfl
  have hr := cylindricalTestProfile_right H a (x := a + 1) le_rfl
  have hy' : y ∈ Icc (cylindricalTestProfile H a (a + 1))
      (cylindricalTestProfile H a a) := by
    rw [hl, hr]
    exact ⟨hy.1.le, hy.2.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (by linarith : a ≤ a + 1)
    (contDiff_cylindricalTestProfile H a).continuous.continuousOn hy'
  refine ⟨x, hx, fun z hz ↦ ?_⟩
  exact (cylindricalTestProfile_strictAntiOn hH a).injOn
    (cylindricalTestProfile_level_mem hy hz)
    (cylindricalTestProfile_level_mem hy hx) (hz.trans hx.symm)

/-- The unique crossing coordinate, selected from the proved existence theorem. -/
def cylindricalTestProfileLevel {H : ℝ} (hH : 0 < H) (a y : ℝ)
    (hy : -H < y ∧ y < H) : ℝ :=
  (existsUnique_cylindricalTestProfile_level hH a y hy).choose

theorem cylindricalTestProfileLevel_equation {H : ℝ} (hH : 0 < H) (a y : ℝ)
    (hy : -H < y ∧ y < H) :
    cylindricalTestProfile H a (cylindricalTestProfileLevel hH a y hy) = y :=
  (existsUnique_cylindricalTestProfile_level hH a y hy).choose_spec.1

theorem cylindricalTestProfileLevel_mem {H : ℝ} (hH : 0 < H) (a y : ℝ)
    (hy : -H < y ∧ y < H) :
    cylindricalTestProfileLevel hH a y hy ∈ Ioo a (a + 1) :=
  cylindricalTestProfile_level_mem hy (cylindricalTestProfileLevel_equation hH a y hy)

theorem cylindricalTestProfile_level_iff {H : ℝ} (hH : 0 < H) (a y : ℝ)
    (hy : -H < y ∧ y < H) (x : ℝ) :
    cylindricalTestProfile H a x = y ↔ x = cylindricalTestProfileLevel hH a y hy := by
  constructor
  · exact (existsUnique_cylindricalTestProfile_level hH a y hy).choose_spec.2 x
  · rintro rfl
    exact cylindricalTestProfileLevel_equation hH a y hy

/-- The single-outgoing profile stays above the compact trace body. -/
def cylindricalTestOutgoingProfile (C H : ℝ) : ℝ → ℝ :=
  cylindricalTestProfile H (C + 1)

/-- The two-incoming profile stays below the compact trace body. -/
def cylindricalTestIncomingProfile (C H : ℝ) : ℝ → ℝ :=
  cylindricalTestProfile H (-C - 2)

theorem cylindricalTestProfiles_equal_left {C : ℝ} (hC : 0 < C) (H : ℝ)
    {x : ℝ} (hx : x ≤ -C - 2) :
    cylindricalTestOutgoingProfile C H x = H ∧
      cylindricalTestIncomingProfile C H x = H := by
  exact ⟨cylindricalTestProfile_left H (C + 1) (by linarith),
    cylindricalTestProfile_left H (-C - 2) hx⟩

theorem cylindricalTestProfiles_equal_right {C : ℝ} (hC : 0 < C) (H : ℝ)
    {x : ℝ} (hx : C + 2 ≤ x) :
    cylindricalTestOutgoingProfile C H x = -H ∧
      cylindricalTestIncomingProfile C H x = -H := by
  exact ⟨cylindricalTestProfile_right H (C + 1) (by linarith),
    cylindricalTestProfile_right H (-C - 2) (by linarith)⟩

theorem cylindricalTestProfiles_central {C : ℝ} (_hC : 0 < C) (H : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-C) C) :
    cylindricalTestOutgoingProfile C H x = H ∧
      cylindricalTestIncomingProfile C H x = -H := by
  exact ⟨cylindricalTestProfile_left H (C + 1) (by linarith [hx.2]),
    cylindricalTestProfile_right H (-C - 2) (by linarith [hx.1])⟩

theorem cylindricalTestProfiles_difference_hasCompactSupport {C : ℝ}
    (hC : 0 < C) (H : ℝ) :
    HasCompactSupport (fun x ↦ cylindricalTestIncomingProfile C H x -
      cylindricalTestOutgoingProfile C H x) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-C - 2) (C + 2)))
  intro x hx
  by_cases hl : x ≤ -C - 2
  · obtain ⟨h₀, h₁⟩ := cylindricalTestProfiles_equal_left hC H hl
    simp [h₀, h₁]
  · have hr : C + 2 ≤ x := by
      by_contra hn
      exact hx ⟨(le_of_not_ge hl), (le_of_not_ge hn)⟩
    obtain ⟨h₀, h₁⟩ := cylindricalTestProfiles_equal_right hC H hr
    simp [h₀, h₁]

/-- These particular graphs, not supplied input curves, are proper smooth
embeddings. -/
theorem cylindricalTestProfile_isProperMap (H a : ℝ) :
    IsProperMap (cobordismFixedPlanarParam (cylindricalTestProfile H a)) := by
  apply isProperMap_of_comp_of_t2
    (contDiff_cobordismFixedPlanarParam (contDiff_cylindricalTestProfile H a)).continuous
    Complex.continuous_re
  change IsProperMap (fun x : ℝ ↦ x)
  exact isProperMap_id

/-- The actual smooth graph embedding attached to the constructed profile. -/
def cylindricalTestProfileEmbedding (H a : ℝ) :
    SmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ ℝ ℂ :=
  cobordismFixedPlanarEmbedding (contDiff_cylindricalTestProfile H a)

@[simp] theorem cylindricalTestProfileEmbedding_apply (H a x : ℝ) :
    cylindricalTestProfileEmbedding H a x =
      cobordismFixedPlanarParam (cylindricalTestProfile H a) x := by
  simp only [cylindricalTestProfileEmbedding, cobordismFixedPlanarEmbedding,
    SmoothEmbedding.ofIsSmoothEmbedding_apply]

/-- The complete ambient Hamiltonian shear maps the chosen outgoing graph
to the affine moving graph and fixes both common tails for every real time. -/
theorem cylindricalTestProfiles_shear {C : ℝ} (hC : 0 < C) (H r : ℝ) :
    (∀ x : ℝ, PlanarGraphContinuation.shear
      (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r
      (x, cylindricalTestOutgoingProfile C H x) =
        (x, PlanarGraphContinuation.height
          (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r x)) ∧
    (∀ z : ℝ × ℝ, z.1 ≤ -C - 2 ∨ C + 2 ≤ z.1 →
      PlanarGraphContinuation.shear
        (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r z = z) := by
  refine ⟨fun x ↦ PlanarGraphContinuation.shear_graph _ _ r x, ?_⟩
  intro z hz
  apply PlanarGraphContinuation.shear_eq_self_of_eq
  rcases hz with hl | hr
  · obtain ⟨h₀, h₁⟩ := cylindricalTestProfiles_equal_left hC H hl
    exact h₀.trans h₁.symm
  · obtain ⟨h₀, h₁⟩ := cylindricalTestProfiles_equal_right hC H hr
    exact h₀.trans h₁.symm

/-- Every interpolating graph is smooth, with a bound independent of the
interpolation parameter in `[0,1]`. -/
theorem cylindricalTestProfiles_moving_bounds {H : ℝ} (hH : 0 ≤ H) (C : ℝ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |PlanarGraphContinuation.height
      (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r x| ≤ H := by
  have h₀ := cylindricalTestProfile_bounds hH (C + 1) x
  have h₁ := cylindricalTestProfile_bounds hH (-C - 2) x
  apply abs_le.mpr
  change -H ≤ cylindricalTestOutgoingProfile C H x +
      r * (cylindricalTestIncomingProfile C H x - cylindricalTestOutgoingProfile C H x) ∧
    cylindricalTestOutgoingProfile C H x +
      r * (cylindricalTestIncomingProfile C H x - cylindricalTestOutgoingProfile C H x) ≤ H
  change -H ≤ cylindricalTestProfile H (C + 1) x +
      r * (cylindricalTestProfile H (-C - 2) x - cylindricalTestProfile H (C + 1) x) ∧
    cylindricalTestProfile H (C + 1) x +
      r * (cylindricalTestProfile H (-C - 2) x - cylindricalTestProfile H (C + 1) x) ≤ H
  constructor
  · nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr h₁.1),
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h₀.1)]
  · nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr h₁.2),
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h₀.2)]

theorem contDiff_cylindricalTestProfiles_shear (C H : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
      PlanarGraphContinuation.shear
        (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) p.1 p.2) := by
  have h₀ := contDiff_cylindricalTestProfile H (C + 1)
  have h₁ := contDiff_cylindricalTestProfile H (-C - 2)
  change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
    (p.2.1, p.2.2 + p.1 * (cylindricalTestProfile H (-C - 2) p.2.1 -
      cylindricalTestProfile H (C + 1) p.2.1)))
  exact contDiff_snd.fst.prodMk (contDiff_snd.snd.add
    (contDiff_fst.mul ((h₁.comp contDiff_snd.fst).sub (h₀.comp contDiff_snd.fst))))

/-- The isotopy is complete for all real times, with the displayed inverse.
Its Hamiltonian is the existing negative integral primitive. -/
theorem cylindricalTestProfiles_complete_hamiltonian (C H r : ℝ) :
    (∀ z : ℝ × ℝ, PlanarGraphContinuation.shear
      (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) (-r)
      (PlanarGraphContinuation.shear
        (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r z) = z) ∧
    (∀ z v : ℝ × ℝ, fderiv ℝ (fun w : ℝ × ℝ ↦
        -PlanarGraphContinuation.primitive
          (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) w.1) z v =
      (0 : ℝ) * v.2 -
        (cylindricalTestIncomingProfile C H z.1 - cylindricalTestOutgoingProfile C H z.1) * v.1) := by
  refine ⟨?_, ?_⟩
  · intro z
    rw [PlanarGraphContinuation.shear_add]
    simp
  · exact PlanarGraphContinuation.hamiltonian_directional_derivative
      (contDiff_cylindricalTestProfile H (C + 1)).continuous
      (contDiff_cylindricalTestProfile H (-C - 2)).continuous

theorem contDiff_cylindricalTestProfiles_moving (C H r : ℝ) :
    ContDiff ℝ ∞ (PlanarGraphContinuation.height
      (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r) :=
  (contDiff_cylindricalTestProfile H (C + 1)).add (contDiff_const.mul
    ((contDiff_cylindricalTestProfile H (-C - 2)).sub
      (contDiff_cylindricalTestProfile H (C + 1))))

theorem cylindricalTestProfiles_moving_tails {C : ℝ} (hC : 0 < C) (H r : ℝ) :
    (∀ x : ℝ, x ≤ -C - 2 → PlanarGraphContinuation.height
      (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r x = H) ∧
    (∀ x : ℝ, C + 2 ≤ x → PlanarGraphContinuation.height
      (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r x = -H) := by
  constructor
  · intro x hx
    obtain ⟨h₀, h₁⟩ := cylindricalTestProfiles_equal_left hC H hx
    simp [PlanarGraphContinuation.height, h₀, h₁]
  · intro x hx
    obtain ⟨h₀, h₁⟩ := cylindricalTestProfiles_equal_right hC H hx
    simp [PlanarGraphContinuation.height, h₀, h₁]

/-- The same explicit shear on the literal complex plane of the trace. -/
def cylindricalTestComplexShear (C H r : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, z.im + r *
    (cylindricalTestIncomingProfile C H z.re - cylindricalTestOutgoingProfile C H z.re)⟩

theorem cylindricalTestComplexShear_add (C H r t : ℝ) (z : ℂ) :
    cylindricalTestComplexShear C H r (cylindricalTestComplexShear C H t z) =
      cylindricalTestComplexShear C H (r + t) z := by
  apply Complex.ext
  · rfl
  · dsimp [cylindricalTestComplexShear]
    ring

@[simp] theorem cylindricalTestComplexShear_zero (C H : ℝ) (z : ℂ) :
    cylindricalTestComplexShear C H 0 z = z := by
  apply Complex.ext <;> simp [cylindricalTestComplexShear]

theorem contDiff_cylindricalTestComplexShear (C H : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ cylindricalTestComplexShear C H p.1 p.2) := by
  have h₀ := contDiff_cylindricalTestProfile H (C + 1)
  have h₁ := contDiff_cylindricalTestProfile H (-C - 2)
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦
      (p.1 * (cylindricalTestIncomingProfile C H p.2.re -
        cylindricalTestOutgoingProfile C H p.2.re) : ℂ)) :=
    by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_sub,
        cylindricalTestIncomingProfile, cylindricalTestOutgoingProfile] using
        Complex.ofRealCLM.contDiff.comp
          (contDiff_fst.mul ((h₁.comp hre).sub (h₀.comp hre)))
  have hf := contDiff_snd.add (hd.mul
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℂ ↦ Complex.I)))
  convert hf using 1
  funext p
  apply Complex.ext <;> simp [cylindricalTestComplexShear]

/-- At every time the ambient motion is a genuine homeomorphism with a smooth
inverse (the negative-time motion). Joint smoothness is proved above. -/
def cylindricalTestComplexShearHomeomorph (C H r : ℝ) : ℂ ≃ₜ ℂ where
  toFun := cylindricalTestComplexShear C H r
  invFun := cylindricalTestComplexShear C H (-r)
  left_inv z := by rw [cylindricalTestComplexShear_add]; simp
  right_inv z := by rw [cylindricalTestComplexShear_add]; simp
  continuous_toFun := ((contDiff_cylindricalTestComplexShear C H).comp
    (contDiff_const.prodMk contDiff_id)).continuous
  continuous_invFun := ((contDiff_cylindricalTestComplexShear C H).comp
    (contDiff_const.prodMk contDiff_id)).continuous

theorem cylindricalTestComplexShear_graph (C H r x : ℝ) :
    cylindricalTestComplexShear C H r
      (cobordismFixedPlanarParam (cylindricalTestOutgoingProfile C H) x) =
    cobordismFixedPlanarParam
      (PlanarGraphContinuation.height
        (cylindricalTestOutgoingProfile C H) (cylindricalTestIncomingProfile C H) r) x := rfl

theorem cylindricalTestComplexShear_one_graph (C H x : ℝ) :
    cylindricalTestComplexShear C H 1
      (cobordismFixedPlanarParam (cylindricalTestOutgoingProfile C H) x) =
      cobordismFixedPlanarParam (cylindricalTestIncomingProfile C H) x := by
  rw [cylindricalTestComplexShear_graph]
  apply Complex.ext <;> simp [cobordismFixedPlanarParam, PlanarGraphContinuation.height]

theorem cylindricalTestComplexShear_tails {C : ℝ} (hC : 0 < C) (H r : ℝ)
    {z : ℂ} (hz : z.re ≤ -C - 2 ∨ C + 2 ≤ z.re) :
    cylindricalTestComplexShear C H r z = z := by
  have h := (cylindricalTestProfiles_shear hC H r).2 (z.re, z.im) hz
  have he := congrArg Prod.snd h
  apply Complex.ext
  · rfl
  · exact he

end JainFirst.Pairwise
