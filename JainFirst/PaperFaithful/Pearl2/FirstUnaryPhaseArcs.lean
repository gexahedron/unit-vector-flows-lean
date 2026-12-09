module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Piecewise

/-!
# The two physical phase arcs

The argument of the actual second boundary mark gives its angle from
the output. The two removed points are the collision and the antipode.
The two connected pieces have the ordinary open-interval topology.
-/

public noncomputable section

open Complex Filter Function Set Topology
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false

/-- The signed half-circle angle coordinate. The Boolean is true on the upper arc. -/
abbrev OpenPhaseArcs := Bool × Ioo (0 : ℝ) Real.pi

private def phaseArg (w : MinimumPhase) : ℝ := Complex.arg (w.val : ℂ)

private theorem phase_im_ne_zero (w : MinimumPhase) : (w.val : ℂ).im ≠ 0 := by
  intro h
  have hn := Complex.sq_norm (w.val : ℂ)
  rw [w.val.norm_coe, Complex.normSq_apply, h] at hn
  have hp : ((w.val : ℂ).re - 1) * ((w.val : ℂ).re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hp | hp
  · apply w.property.1
    apply Subtype.ext
    apply Complex.ext
    · simpa using sub_eq_zero.mp hp
    · exact h
  · apply w.property.2
    apply Subtype.ext
    apply Complex.ext
    · have he : (w.val : ℂ).re = -1 := by linarith
      simpa using he
    · simpa using h

private theorem phase_arg_bounds (w : MinimumPhase) :
    -Real.pi < phaseArg w ∧ phaseArg w < Real.pi ∧ phaseArg w ≠ 0 := by
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_, ?_⟩
  · intro h
    apply w.property.2
    apply Circle.injective_arg
    change phaseArg w = Complex.arg (-1 : ℂ)
    rw [Complex.arg_neg_one]
    exact h
  · intro h
    exact w.property.1 (Circle.arg_eq_zero.mp h)

private theorem phaseArg_continuous : Continuous phaseArg := by
  rw [continuous_iff_continuousAt]
  intro w
  have h : ContinuousAt Complex.arg (w.val : ℂ) :=
    Complex.continuousAt_arg (Or.inr (phase_im_ne_zero w))
  exact ContinuousAt.comp (f := fun w : MinimumPhase ↦ (w.val : ℂ)) (x := w) h
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt

private def toArcs (w : MinimumPhase) : OpenPhaseArcs :=
  (decide (0 < phaseArg w), ⟨|phaseArg w|, abs_pos.mpr (phase_arg_bounds w).2.2,
    abs_lt.2 ⟨(phase_arg_bounds w).1, (phase_arg_bounds w).2.1⟩⟩)

private def signedAngle (a : OpenPhaseArcs) : ℝ := if a.1 then a.2.val else -a.2.val

private theorem signedAngle_bounds (a : OpenPhaseArcs) :
    -Real.pi < signedAngle a ∧ signedAngle a < Real.pi ∧ signedAngle a ≠ 0 := by
  obtain ⟨b, t⟩ := a
  have hpos := t.property.1
  have hpi := t.property.2
  cases b <;> dsimp [signedAngle] <;> constructor <;> try linarith [Real.pi_pos]
  all_goals constructor <;> linarith [Real.pi_pos]

private def fromArcs (a : OpenPhaseArcs) : MinimumPhase := by
  have h := signedAngle_bounds a
  have harg : Complex.arg ((Circle.exp (signedAngle a) : Circle) : ℂ) = signedAngle a :=
    Circle.arg_exp h.1 h.2.1.le
  refine ⟨Circle.exp (signedAngle a), ?_, ?_⟩
  · intro he
    have hzero := Circle.arg_eq_zero.mpr he
    exact h.2.2 (harg.symm.trans hzero)
  · intro he
    have hn := congrArg (fun w : Circle ↦ Complex.arg (w : ℂ)) he
    have hp : Complex.arg ((Circle.exp (signedAngle a) : Circle) : ℂ) = Real.pi := by
      simpa only [Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] using hn
    exact h.2.1.ne (harg.symm.trans hp)

private theorem toArcs_left_inv (w : MinimumPhase) : fromArcs (toArcs w) = w := by
  apply Subtype.ext
  change Circle.exp (signedAngle (toArcs w)) = w.val
  have hθ : signedAngle (toArcs w) = phaseArg w := by
    unfold signedAngle toArcs
    by_cases h : 0 < phaseArg w
    · simp [h, abs_of_pos h]
    · simp [h, abs_of_nonpos (le_of_not_gt h)]
  rw [hθ]
  exact Circle.exp_arg w.val

private theorem toArcs_right_inv (a : OpenPhaseArcs) : toArcs (fromArcs a) = a := by
  have h := signedAngle_bounds a
  have harg : phaseArg (fromArcs a) = signedAngle a := Circle.arg_exp h.1 h.2.1.le
  obtain ⟨b, t⟩ := a
  have ht := t.property.1
  apply Prod.ext
  · change decide (0 < phaseArg (fromArcs (b,t))) = b
    rw [harg]
    cases b
    · simp [signedAngle, ht.le]
    · simp [signedAngle, ht]
  · apply Subtype.ext
    change |phaseArg (fromArcs (b,t))| = t.val
    rw [harg]
    cases b <;> simp [signedAngle, abs_of_pos ht]

private theorem toArcs_continuous : Continuous toArcs := by
  apply Continuous.prodMk
  · apply (continuous_bool_rng true).2
    have hf : (fun w : MinimumPhase ↦ decide (0 < phaseArg w)) ⁻¹' {true} = phaseArg ⁻¹' Ioi 0 := by
      ext w; simp
    rw [hf]
    refine ⟨?_, isOpen_Ioi.preimage phaseArg_continuous⟩
    apply isOpen_compl_iff.1
    have he : (phaseArg ⁻¹' Ioi (0 : ℝ))ᶜ = phaseArg ⁻¹' Iio 0 := by
      ext w
      simp only [mem_compl_iff, mem_preimage, mem_Ioi, mem_Iio, not_lt]
      exact ⟨fun h ↦ lt_of_le_of_ne h (phase_arg_bounds w).2.2, le_of_lt⟩
    rw [he]
    exact isOpen_Iio.preimage phaseArg_continuous
  · exact phaseArg_continuous.abs.subtype_mk _

private theorem signedAngle_continuous : Continuous signedAngle := by
  let P : Set OpenPhaseArcs := (Prod.fst : OpenPhaseArcs → Bool) ⁻¹' {true}
  have hP : IsClopen P := (isClopen_discrete {true}).preimage continuous_fst
  have h : Continuous (fun x : OpenPhaseArcs ↦ x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact h.if (p := fun x ↦ x.1 = true) (by
    intro a ha
    change a ∈ frontier P at ha
    rw [frontier, hP.1.closure_eq, hP.2.interior_eq, sdiff_self] at ha
    exact ha.elim) h.neg

private theorem fromArcs_continuous : Continuous fromArcs :=
  (Circle.exp.continuous.comp signedAngle_continuous).subtype_mk _

/-- The two halves of the actual source circle give the two open intervals,
with continuous maps in both directions and the physical second mark retained. -/
def minimumPhaseHomeomorphArcs : MinimumPhase ≃ₜ OpenPhaseArcs where
  toEquiv := ⟨toArcs, fromArcs, toArcs_left_inv, toArcs_right_inv⟩
  continuous_toFun := toArcs_continuous
  continuous_invFun := fromArcs_continuous

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
