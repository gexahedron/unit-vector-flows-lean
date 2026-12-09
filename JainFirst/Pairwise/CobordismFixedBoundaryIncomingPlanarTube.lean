module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic

/-! Boundary straightening at a planar crossing without changing its centre jet.
The boundary time is left unrestricted in the definition, allowing a smooth extension. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Subtract precisely the value and linear part at the crossing. -/
def incomingPlanarCorrection (σ : ℝ → ℝ) (x m : ℝ) (r : ℝ) : ℝ :=
  σ (x + r) - σ x - m * r

theorem incomingPlanarCorrection_hasDerivAt {σ : ℝ → ℝ} {x m : ℝ}
    (h : HasDerivAt σ m x) :
    HasDerivAt (incomingPlanarCorrection σ x m) 0 0 := by
  have ha : HasDerivAt (fun r : ℝ ↦ x + r) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add x
  have hc := (show HasDerivAt σ m (x + (0 : ℝ)) by simpa using h).comp 0 ha
  have hl : HasDerivAt (fun r : ℝ ↦ m * r) m 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul m
  have hsub := HasDerivAt.sub (HasDerivAt.sub_const (σ x) hc) hl
  rw [mul_one, sub_self] at hsub
  unfold incomingPlanarCorrection
  exact hsub

/-- The tube in real/imaginary coordinates, correcting only its imaginary component. -/
def incomingPlanarTube (σ : ℝ → ℝ) (x m t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (x + v.1, σ x + v.2 + (1 - t) * incomingPlanarCorrection σ x m v.1)

/-- The inverse exists on the entire planar fibre, not just near the centre. -/
def incomingPlanarTubeInverse (σ : ℝ → ℝ) (x m t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - x, z.2 - σ x - (1 - t) * incomingPlanarCorrection σ x m (z.1 - x))

theorem incomingPlanarTube_leftInverse (σ : ℝ → ℝ) (x m t : ℝ) :
    Function.LeftInverse (incomingPlanarTubeInverse σ x m t) (incomingPlanarTube σ x m t) := by
  intro v
  have hx : x + v.1 - x = v.1 := by ring
  apply Prod.ext
  · exact hx
  · change σ x + v.2 + (1-t) * incomingPlanarCorrection σ x m v.1 - σ x -
      (1-t) * incomingPlanarCorrection σ x m (x + v.1 - x) = v.2
    rw [hx]
    ring

theorem incomingPlanarTube_rightInverse (σ : ℝ → ℝ) (x m t : ℝ) :
    Function.RightInverse (incomingPlanarTubeInverse σ x m t) (incomingPlanarTube σ x m t) := by
  intro z
  apply Prod.ext <;> simp only [incomingPlanarTube, incomingPlanarTubeInverse] <;> ring

/-- On the lower boundary the slope line maps to the literal lower graph. -/
theorem incomingPlanarTube_lower (σ : ℝ → ℝ) (x m r : ℝ) :
    incomingPlanarTube σ x m 0 (r, m * r) = (x + r, σ (x + r)) := by
  apply Prod.ext <;> simp [incomingPlanarTube, incomingPlanarCorrection]

/-- At the upper boundary the horizontal line maps to the literal upper line. -/
theorem incomingPlanarTube_upper (σ : ℝ → ℝ) (x m r : ℝ) :
    incomingPlanarTube σ x m 1 (r, 0) = (x + r, σ x) := by
  simp [incomingPlanarTube]

theorem incomingPlanarTube_centre (σ : ℝ → ℝ) (x m t : ℝ) :
    incomingPlanarTube σ x m t 0 = (x, σ x) := by
  simp [incomingPlanarTube, incomingPlanarCorrection]

/-- Vary time and displacement together. Both the pure time derivative
and the first state derivative of the correction vanish at zero displacement. -/
theorem incomingPlanarTube_correction_hasFDerivAt {σ : ℝ → ℝ} {x m : ℝ}
    (h : HasDerivAt σ m x) (t : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (1-p.1) * incomingPlanarCorrection σ x m p.2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (t,0) := by
  have hr := (incomingPlanarCorrection_hasDerivAt h).hasFDerivAt.comp (t,(0 : ℝ))
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,(0 : ℝ))))
  have hr' : HasFDerivAt (fun p : ℝ × ℝ ↦ incomingPlanarCorrection σ x m p.2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (t,0) := by
    simpa [Function.comp_def] using hr
  have ht := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (t, (0 : ℝ))).sub
    (hasFDerivAt_fst (p := (t,(0 : ℝ))))
  have hmul := ht.mul hr'
  rw [show incomingPlanarCorrection σ x m 0 = 0 by simp [incomingPlanarCorrection],
    zero_smul, smul_zero, add_zero] at hmul
  exact hmul

/-- At the centre the tube uses the unchanged planar state frame. -/
theorem incomingPlanarTube_state_hasFDerivAt {σ : ℝ → ℝ} {x m : ℝ}
    (h : HasDerivAt σ m x) (t : ℝ) :
    HasFDerivAt (incomingPlanarTube σ x m t) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  have hc := (incomingPlanarTube_correction_hasFDerivAt h t).comp (0 : ℝ × ℝ)
    (((hasFDerivAt_const (𝕜 := ℝ) t (0 : ℝ × ℝ)).prodMk
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))))
  have hc' : HasFDerivAt (fun v : ℝ × ℝ ↦ (1-t) * incomingPlanarCorrection σ x m v.1)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by simpa [Function.comp_def] using hc
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).const_add x
  have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).const_add (σ x)).add hc'
  have he : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  unfold incomingPlanarTube
  simpa only [add_zero, he, Pi.add_apply] using h₁.prodMk h₂

/-- At the lower boundary membership in the original graph is equivalent
to membership in the linear trace plane. -/
theorem incomingPlanarTube_lower_iff (σ : ℝ → ℝ) (x m : ℝ) (v : ℝ × ℝ) :
    (incomingPlanarTube σ x m 0 v).2 = σ ((incomingPlanarTube σ x m 0 v).1) ↔
      v.2 = m * v.1 := by
  simp only [incomingPlanarTube, sub_zero, one_mul, incomingPlanarCorrection]
  constructor <;> intro h <;> linarith

/-- At the upper boundary membership in the original horizontal line
is equivalent to membership in the horizontal trace plane. -/
theorem incomingPlanarTube_upper_iff (σ : ℝ → ℝ) (x m : ℝ) (v : ℝ × ℝ) :
    (incomingPlanarTube σ x m 1 v).2 = σ x ↔ v.2 = 0 := by
  simp [incomingPlanarTube]

/-- The tube's time velocity is the negative of the graph correction.
Consequently its first state variation vanishes at the crossing. -/
theorem incomingPlanarTube_time_hasDerivAt (σ : ℝ → ℝ) (x m t : ℝ) (v : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ (incomingPlanarTube σ x m τ v).2)
      (-incomingPlanarCorrection σ x m v.1) t := by
  have ht := HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)
  simpa [incomingPlanarTube] using
    (HasDerivAt.const_add (σ x + v.2) (HasDerivAt.mul_const
      ht (incomingPlanarCorrection σ x m v.1)))

theorem incomingPlanarTube_timeVariation_hasFDerivAt {σ : ℝ → ℝ} {x m : ℝ}
    (h : HasDerivAt σ m x) (t : ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ deriv (fun τ ↦ (incomingPlanarTube σ x m τ v).2) t)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
  simp_rw [(incomingPlanarTube_time_hasDerivAt σ x m t _).deriv]
  have hc := (incomingPlanarCorrection_hasDerivAt h).hasFDerivAt.comp (0 : ℝ × ℝ)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
  have hn := hc.neg
  simp only [ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.zero_comp, neg_zero] at hn
  exact hn

/-- Smoothness includes the parameter taking the tube between the two boundaries. -/
theorem contDiff_incomingPlanarTube {σ : ℝ → ℝ} (h : ContDiff ℝ ∞ σ) (x m : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ incomingPlanarTube σ x m p.1 p.2) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hi : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ x + p.2.1) :=
    contDiff_const.add hr
  exact hx.prodMk ((contDiff_const.add hi).add
    ((contDiff_const.sub contDiff_fst).mul
      (((h.comp hx).sub contDiff_const).sub (contDiff_const.mul hr))))

/-- Smooth inverse with the same time parameter. -/
theorem contDiff_incomingPlanarTubeInverse {σ : ℝ → ℝ} (h : ContDiff ℝ ∞ σ) (x m : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ incomingPlanarTubeInverse σ x m p.1 p.2) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 - x) :=
    (contDiff_fst.comp contDiff_snd).sub contDiff_const
  have hi : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2 - σ x) :=
    (contDiff_snd.comp contDiff_snd).sub contDiff_const
  exact hr.prodMk (hi.sub ((contDiff_const.sub contDiff_fst).mul
    (((h.comp (contDiff_const.add hr)).sub contDiff_const).sub (contDiff_const.mul hr))))

/-- At a planar crossing the actual planar Cauchy–Riemann residual
of a constant chart displacement is (i) times the physical time velocity.
Its derivative in the chart displacement has no zeroth-order contribution. -/
theorem incomingPlanarTube_planarZeroth_hasFDerivAt {σ : ℝ → ℝ} {x m : ℝ}
    (h : HasDerivAt σ m x) (t : ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ Complex.I *
      Complex.equivRealProdCLM.symm
        (0, deriv (fun τ ↦ (incomingPlanarTube σ x m τ v).2) t))
      (0 : (ℝ × ℝ) →L[ℝ] ℂ) 0 := by
  let L : ℝ →L[ℝ] ℂ :=
    ((Complex.equivRealProdCLM.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ))
  have hv := L.hasFDerivAt.comp (0 : ℝ × ℝ)
    (incomingPlanarTube_timeVariation_hasFDerivAt h t)
  have hI := HasFDerivAt.const_mul hv Complex.I
  rw [ContinuousLinearMap.comp_zero] at hI
  have he : Complex.I • (0 : (ℝ × ℝ) →L[ℝ] ℂ) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change Complex.I * 0 = 0
    exact mul_zero _
  rw [he] at hI
  exact hI

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.incomingPlanarCorrection_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarCorrection_hasDerivAt

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_leftInverse

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_rightInverse

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_lower

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_upper

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_centre

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_correction_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_correction_hasFDerivAt

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_state_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_state_hasFDerivAt

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_lower_iff

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_upper_iff

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_time_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_time_hasDerivAt

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_timeVariation_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_timeVariation_hasFDerivAt

/-- info: 'JainFirst.Pairwise.contDiff_incomingPlanarTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.contDiff_incomingPlanarTube

/-- info: 'JainFirst.Pairwise.contDiff_incomingPlanarTubeInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.contDiff_incomingPlanarTubeInverse

/-- info: 'JainFirst.Pairwise.incomingPlanarTube_planarZeroth_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarTube_planarZeroth_hasFDerivAt
