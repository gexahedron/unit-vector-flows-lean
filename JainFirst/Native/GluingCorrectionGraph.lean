module

public import JainFirst.Floer.V5.Native.Gluing2Parameters
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A homeomorphism onto all small zeros in the Newton slice

This is a model-independent analytic step for polygon and disc-node gluing. The
spaces may be the weighted section and equation spaces of either problem in the
compact monotone setting specified in `GluingNodalMatching`.

The target is the full small zero locus, defined independently of any chosen
correction. Newton uniqueness proves surjectivity onto this locus. Projection to
the parameter is the continuous inverse; its continuity is not an extra input.
The large-neck theorem constructs the inverse operators by the existing Neumann
formula and retains the exponential correction bound.

The coordinate hypotheses are explicit: a uniformly bounded approximate inverse,
vanishing operator error, a uniform quadratic estimate, exponential pregluing
defect, and continuity in fixed Banach coordinates. None is claimed for arbitrary
geometric polygon pairs here. In particular, identifying all solutions in a Gromov
neighbourhood with this slice locus is still the inverse-gluing obligation.
No Morse, pearl, or graph-specific data occur.
-/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Native.Gluing

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complete small slice zero locus, not the image of a gluing map. -/
abbrev SliceZeros (f : P → E → F) (Q : P → F →L[ℝ] E) (A : Set P) (r : ℝ) :=
  {a : P × E // a.1 ∈ A ∧ a.2 ∈ closedBall (0 : E) r ∧
    a.2 ∈ (Q a.1).range ∧ f a.1 a.2 = 0}

section Graph

variable [TopologicalSpace P]

/-- Continuous, unique small slice zeros give a homeomorphism onto the entire
slice zero locus. The inverse is the parameter projection. -/
def sliceZeroHomeomorph (f : P → E → F) (Q : P → F →L[ℝ] E)
    (A : Set P) (r : ℝ) (b : P → E) (hb : ContinuousOn b A)
    (hzero : ∀ p ∈ A, b p ∈ closedBall (0 : E) r ∧
      b p ∈ (Q p).range ∧ f p (b p) = 0)
    (hunique : ∀ p ∈ A, ∀ c ∈ closedBall (0 : E) r,
      c ∈ (Q p).range → f p c = 0 → c = b p) :
    A ≃ₜ SliceZeros f Q A r where
  toFun p := ⟨(p.val, b p.val), p.property, hzero p.val p.property⟩
  invFun z := ⟨z.val.1, z.property.1⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (hunique z.val.1 z.property.1 z.val.2 z.property.2.1
      z.property.2.2.1 z.property.2.2.2).symm
  continuous_toFun := (continuous_subtype_val.prodMk hb.domRestrict).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst.subtype_mk _

/-- Newton estimates construct the homeomorphism; neither a continuous choice of
solutions nor continuity of inverse gluing in these coordinates is assumed. -/
theorem exists_sliceZeroHomeomorph [CompleteSpace E]
    (f : P → E → F) (D : P → E →L[ℝ] F) (Q : P → F →L[ℝ] E)
    (A : Set P) {H C r : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hsmall : 4 * H * C * r ≤ 1)
    (hDQ : ∀ p ∈ A, (D p).comp (Q p) = ContinuousLinearMap.id ℝ F)
    (hQ : ∀ p ∈ A, ‖Q p‖ ≤ H)
    (hquad : ∀ p ∈ A, ∀ b ∈ closedBall (0 : E) r,
      ∀ c ∈ closedBall (0 : E) r,
        ‖StripGluing.remainder (f p) (D p) b -
          StripGluing.remainder (f p) (D p) c‖ ≤ C * (‖b‖ + ‖c‖) * ‖b - c‖)
    (hdefect : ∀ p ∈ A, H * ‖f p 0‖ ≤ r / 2)
    (hf : ∀ b ∈ closedBall (0 : E) r, ContinuousOn (fun p ↦ f p b) A)
    (hDc : ContinuousOn D A) (hQc : ContinuousOn Q A) :
    ∃ e : A ≃ₜ SliceZeros f Q A r,
      (∀ p : A, (e p).val.1 = p.val ∧ ‖(e p).val.2‖ ≤ 2 * H * ‖f p.val 0‖) ∧
      ∀ z, (e.symm z).val = z.val.1 := by
  obtain ⟨b, hbc, hb⟩ := Floer.V5.NativeGluing.exists_continuous_slice_zeros
    f D Q A hH hC hr hsmall hDQ hQ hquad hdefect hf hDc hQc
  let e := sliceZeroHomeomorph f Q A r b hbc
    (fun p hp ↦ ⟨(hb p hp).1, (hb p hp).2.1, (hb p hp).2.2.1⟩)
    (fun p hp ↦ (hb p hp).2.2.2.2.1)
  exact ⟨e, fun p ↦ ⟨rfl, (hb p.val p.property).2.2.2.1⟩, fun _ ↦ rfl⟩

end Graph

/-- A computable residual controls the distance to the corrected zero. This is
an a posteriori estimate for every small slice point, not just an exact zero. -/
theorem norm_sub_zero_le_residual
    (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) {H C r : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) (hQ : ‖Q‖ ≤ H)
    (hsmall : 4 * H * C * r ≤ 1)
    (hquad : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖StripGluing.remainder f D x - StripGluing.remainder f D y‖ ≤
        C * (‖x‖ + ‖y‖) * ‖x - y‖)
    {x b : E} (hx : x ∈ closedBall (0 : E) r) (hb : b ∈ closedBall (0 : E) r)
    (hxs : x ∈ Q.range) (hbs : b ∈ Q.range) (hzero : f b = 0) :
    ‖x - b‖ ≤ 2 * H * ‖f x‖ := by
  have hproj (z : E) (hz : z ∈ Q.range) : Q (D z) = z := by
    obtain ⟨y, rfl⟩ := hz
    exact congrArg Q (DFunLike.congr_fun hDQ y)
  have heq : x - b = Q (f x) -
      Q (StripGluing.remainder f D x - StripGluing.remainder f D b) := by
    simp only [StripGluing.remainder, hzero, map_sub, hproj x hxs, hproj b hbs,
      map_zero]
    abel
  have hcoeff : H * C * (‖x‖ + ‖b‖) ≤ 1 / 2 := by
    have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
    have hb' : ‖b‖ ≤ r := mem_closedBall_zero_iff.mp hb
    have hh : H * C * (‖x‖ + ‖b‖) ≤ H * C * (r + r) := by gcongr
    nlinarith
  have hnorm (y : F) : ‖Q y‖ ≤ H * ‖y‖ :=
    (Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg y))
  have hbound : ‖x - b‖ ≤ H * ‖f x‖ + (1 / 2 : ℝ) * ‖x - b‖ := by
    calc
      ‖x - b‖ = ‖Q (f x) -
          Q (StripGluing.remainder f D x - StripGluing.remainder f D b)‖ :=
        congrArg norm heq
      _ ≤ ‖Q (f x)‖ +
          ‖Q (StripGluing.remainder f D x - StripGluing.remainder f D b)‖ :=
        norm_sub_le _ _
      _ ≤ H * ‖f x‖ + H * (C * (‖x‖ + ‖b‖) * ‖x - b‖) :=
        add_le_add (hnorm _) ((hnorm _).trans
          (mul_le_mul_of_nonneg_left (hquad x hx b hb) hH))
      _ = H * ‖f x‖ + (H * C * (‖x‖ + ‖b‖)) * ‖x - b‖ := by ring
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (x - b)))
  linarith

/-- Large-neck analytic gluing with a homeomorphism onto all small slice zeros.
The exact Neumann inverses and correction bound are part of the conclusion.
Geometric pregluing estimates and Gromov-to-slice recovery remain explicit work. -/
theorem exists_neck_slice_homeomorph [CompleteSpace E] [CompleteSpace F]
    (f : ℝ → E → F) (D : ℝ → E →L[ℝ] F) (S : ℝ → F →L[ℝ] E)
    {A B C δ r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < r) (hδ : 0 < δ)
    (hsmall : 8 * B * C * r ≤ 1)
    (hS : ∀ᶠ R in atTop, ‖S R‖ ≤ B)
    (happrox : Tendsto (fun R ↦ ‖(D R).comp (S R) - ContinuousLinearMap.id ℝ F‖)
      atTop (𝓝 0))
    (hquad : ∀ᶠ R in atTop, ∀ x ∈ closedBall (0 : E) r,
      ∀ y ∈ closedBall (0 : E) r,
        ‖StripGluing.remainder (f R) (D R) x -
          StripGluing.remainder (f R) (D R) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hdefect : ∀ᶠ R in atTop, ‖f R 0‖ ≤ A * Real.exp (-(δ * R)))
    (hf : ∀ x ∈ closedBall (0 : E) r, Continuous (fun R ↦ f R x))
    (hDc : Continuous D) (hSc : Continuous S) :
    ∃ (R₀ : ℝ) (Q : ℝ → F →L[ℝ] E), ContinuousOn Q (Ioi R₀) ∧
      (∀ R ∈ Ioi R₀, (D R).comp (Q R) = ContinuousLinearMap.id ℝ F ∧
        ‖Q R‖ ≤ 2 * B) ∧
      ∃ e : Ioi R₀ ≃ₜ SliceZeros f Q (Ioi R₀) r,
        (∀ R, (e R).val.1 = R.val ∧
          ‖(e R).val.2‖ ≤ 4 * B * A * Real.exp (-(δ * R.val))) ∧
        ∀ z, (e.symm z).val = z.val.1 := by
  have herror : ∀ᶠ R in atTop,
      ‖(D R).comp (S R) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2 :=
    (happrox.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono
      fun _ h ↦ h.le
  have hsize : ∀ᶠ R in atTop, (2 * B) * (A * Real.exp (-(δ * R))) ≤ r / 2 := by
    have ht : Tendsto (fun R : ℝ ↦ (2 * B) * (A * Real.exp (-(δ * R))))
        atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul A).const_mul (2 * B)
    exact (ht.eventually_lt_const (by linarith : (0 : ℝ) < r / 2)).mono fun _ h ↦ h.le
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hS.and (herror.and
    (hquad.and (hdefect.and hsize))))
  let Q R := Floer.V5.NativeGluing.neumannRightInverse (D R) (S R)
  have hR R (hR : R ∈ Ioi R₀) := hR₀ R hR.le
  have hDQ R (h : R ∈ Ioi R₀) : (D R).comp (Q R) = ContinuousLinearMap.id ℝ F :=
    (Floer.V5.NativeGluing.neumannRightInverse_spec (D R) (S R)
      (by linarith [(hR R h).2.1])).1
  have hQ R (h : R ∈ Ioi R₀) : ‖Q R‖ ≤ 2 * B :=
    (Floer.V5.NativeGluing.neumannRightInverse_norm_le (D R) (S R)
      (hR R h).2.1).trans (by gcongr; exact (hR R h).1)
  have hQc : ContinuousOn Q (Ioi R₀) := by
    intro R h
    exact (Floer.V5.NativeGluing.continuousAt_neumannRightInverse
      hDc.continuousAt hSc.continuousAt (by linarith [(hR R h).2.1])).continuousWithinAt
  have hdef R (h : R ∈ Ioi R₀) : (2 * B) * ‖f R 0‖ ≤ r / 2 :=
    (mul_le_mul_of_nonneg_left (hR R h).2.2.2.1 (by positivity)).trans (hR R h).2.2.2.2
  obtain ⟨e, he, hinv⟩ := exists_sliceZeroHomeomorph f D Q (Ioi R₀)
    (by positivity) hC hr.le (by nlinarith) hDQ hQ
    (fun R h ↦ (hR R h).2.2.1) hdef
    (fun x hx ↦ (hf x hx).continuousOn) hDc.continuousOn hQc
  refine ⟨R₀, Q, hQc, fun R h ↦ ⟨hDQ R h, hQ R h⟩, e, ?_, hinv⟩
  intro R
  refine ⟨(he R).1, (he R).2.trans ?_⟩
  calc
    2 * (2 * B) * ‖f R.val 0‖ ≤
        2 * (2 * B) * (A * Real.exp (-(δ * R.val))) :=
      mul_le_mul_of_nonneg_left (hR R.val R.property).2.2.2.1 (by positivity)
    _ = _ := by ring

end JainFirst.Native.Gluing
