module

public import TauCeti.Analysis.Normed.Operator.Surjective
public import Mathlib.Analysis.Normed.Ring.Units
public import TauCeti.Analysis.Fredholm.UniversalLevelSet

/-!
# Right inverses for strip gluing

The analytic input to the strip construction is a bounded splice of right inverses whose
composition with the glued operator tends to the identity in operator norm. This file proves
the correction and uniform bound, without making a geometric splice estimate an instance field.
The Neumann-series argument is backported from the newer Tau Ceti
`Analysis/Normed/Operator/Surjective.lean`, and checked on the pinned Lean 4.36 toolchain.
The spaces may be weighted Sobolev spaces, provided their norms make the stated estimates true.
-/

public noncomputable section

open Filter Function
open scoped Topology

namespace JainFirst.StripGluing

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Correct an approximate right inverse by a Neumann series, with its quantitative bound. -/
theorem exists_rightInverse_of_approx [CompleteSpace F] (D : E →L[ℝ] F)
    (S : F →L[ℝ] E) (h : ‖D.comp S - ContinuousLinearMap.id ℝ F‖ < 1) :
    ∃ Q : F →L[ℝ] E, D.comp Q = ContinuousLinearMap.id ℝ F ∧
      ‖Q‖ ≤ ‖S‖ * (1 - ‖D.comp S - ContinuousLinearMap.id ℝ F‖)⁻¹ := by
  set t : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - D.comp S
  have ht : ‖t‖ < 1 := by rwa [norm_sub_rev]
  set U := Units.oneSub t ht
  have hU : (U : F →L[ℝ] F) = D.comp S := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  refine ⟨S.comp ((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F), ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, ← hU, ← ContinuousLinearMap.mul_def,
      Units.mul_inv, ContinuousLinearMap.one_def]
  · rw [norm_sub_rev]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg S))
    rw [← Ring.inverse_unit, Units.val_oneSub]
    have hinv : ‖Ring.inverse (1 - t)‖ ≤
        ‖(1 : F →L[ℝ] F)‖ - 1 + (1 - ‖t‖)⁻¹ := by
      rw [NormedRing.inverse_one_sub t ht]
      exact tsum_geometric_le_of_norm_lt_one t ht
    refine hinv.trans ?_
    have h1 : ‖(1 : F →L[ℝ] F)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    linarith

/-- An approximate right inverse with defect at most one half gives a right inverse with
at most twice its norm. -/
theorem exists_rightInverse_of_approx_half [CompleteSpace F] (D : E →L[ℝ] F)
    (S : F →L[ℝ] E) (h : ‖D.comp S - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2) :
    ∃ Q : F →L[ℝ] E, D.comp Q = ContinuousLinearMap.id ℝ F ∧ ‖Q‖ ≤ 2 * ‖S‖ := by
  obtain ⟨Q, hQ, hnorm⟩ := exists_rightInverse_of_approx D S (by linarith)
  refine ⟨Q, hQ, hnorm.trans ?_⟩
  have hinv : (1 - ‖D.comp S - ContinuousLinearMap.id ℝ F‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (norm_nonneg S)

/-- A uniformly bounded approximate splice whose defect tends to zero yields uniformly
bounded right inverses for every sufficiently large neck length. The splice estimate is an
explicit premise, not a consequence of surjectivity of the two component operators alone. -/
theorem eventually_exists_uniform_rightInverse [CompleteSpace F]
    (D : ℝ → E →L[ℝ] F) (S : ℝ → F →L[ℝ] E) {B : ℝ}
    (hbound : ∀ᶠ R in atTop, ‖S R‖ ≤ B)
    (herror : Tendsto (fun R ↦ ‖(D R).comp (S R) - ContinuousLinearMap.id ℝ F‖)
      atTop (𝓝 0)) :
    ∀ᶠ R in atTop, ∃ Q : F →L[ℝ] E,
      (D R).comp Q = ContinuousLinearMap.id ℝ F ∧ ‖Q‖ ≤ 2 * B := by
  filter_upwards [hbound, herror.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with R hB hR
  obtain ⟨Q, hQ, hnorm⟩ := exists_rightInverse_of_approx_half (D R) (S R) hR.le
  exact ⟨Q, hQ, hnorm.trans (by gcongr)⟩

/-- A surjective Fredholm operator has a bounded linear right inverse. This uses the existing
Fredholm splitting theorem, so surjectivity is not confused with a split epimorphism in general.
-/
theorem exists_rightInverse_of_surjective_fredholm (D : E →L[ℝ] F)
    (hFred : D.IsFredholm) (honto : Surjective D) :
    ∃ Q : F →L[ℝ] E, D.comp Q = ContinuousLinearMap.id ℝ F := by
  have hcop : Surjective (D.coprod (0 : ℝ →L[ℝ] F)) := by
    intro y
    obtain ⟨x, hx⟩ := honto y
    exact ⟨(x, 0), by simpa using hx⟩
  obtain ⟨Q, hQ⟩ := hFred.hasRightInverse_coprod hcop
  refine ⟨(ContinuousLinearMap.fst ℝ E ℝ).comp Q, ?_⟩
  ext y
  simpa using hQ y

/-- Surjective Fredholm component operators supply a right inverse for the broken operator
on the product spaces. The neck estimates are separate from this endpoint splitting. -/
theorem exists_broken_rightInverse {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (Dᵤ : E →L[ℝ] F) (Dᵥ : E' →L[ℝ] F')
    (hFredᵤ : Dᵤ.IsFredholm) (hFredᵥ : Dᵥ.IsFredholm)
    (hontoᵤ : Surjective Dᵤ) (hontoᵥ : Surjective Dᵥ) :
    ∃ (Qᵤ : F →L[ℝ] E) (Qᵥ : F' →L[ℝ] E'),
      Dᵤ.comp Qᵤ = ContinuousLinearMap.id ℝ F ∧
      Dᵥ.comp Qᵥ = ContinuousLinearMap.id ℝ F' ∧
      (Dᵤ.prodMap Dᵥ).comp (Qᵤ.prodMap Qᵥ) = ContinuousLinearMap.id ℝ (F × F') := by
  obtain ⟨Qᵤ, hQᵤ⟩ := exists_rightInverse_of_surjective_fredholm Dᵤ hFredᵤ hontoᵤ
  obtain ⟨Qᵥ, hQᵥ⟩ := exists_rightInverse_of_surjective_fredholm Dᵥ hFredᵥ hontoᵥ
  refine ⟨Qᵤ, Qᵥ, hQᵤ, hQᵥ, ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  exact Prod.ext (DFunLike.congr_fun hQᵤ y.1) (DFunLike.congr_fun hQᵥ y.2)

section Splice

variable {E₀ F₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]

/-- The defect of a spliced inverse is exactly the commutator defect followed by the broken
right inverse and the target cutoff. This identity is independent of the Sobolev realization. -/
theorem splice_defect (D : E →L[ℝ] F) (D₀ : E₀ →L[ℝ] F₀) (Q₀ : F₀ →L[ℝ] E₀)
    (cut : F →L[ℝ] F₀) (patch : E₀ →L[ℝ] E) (merge : F₀ →L[ℝ] F)
    (hQ : D₀.comp Q₀ = ContinuousLinearMap.id ℝ F₀)
    (hpartition : merge.comp cut = ContinuousLinearMap.id ℝ F) :
    D.comp (patch.comp (Q₀.comp cut)) - ContinuousLinearMap.id ℝ F =
      (D.comp patch - merge.comp D₀).comp (Q₀.comp cut) := by
  ext y
  have hQy : D₀ (Q₀ (cut y)) = cut y := DFunLike.congr_fun hQ (cut y)
  have hpy : merge (cut y) = y := DFunLike.congr_fun hpartition y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    sub_apply, hQy, hpy]

/-- Uniform cutoff and patch norms, an exact target partition, and a vanishing operator
commutator imply a uniform right inverse. For two strips take `D₀ = Dᵤ.prodMap Dᵥ` and
`Q₀ = Qᵤ.prodMap Qᵥ`; the endpoint right inverses follow from surjective Fredholmness.
All estimates that depend on the geometry of the neck are explicit premises. -/
theorem eventually_exists_uniform_rightInverse_of_splice [CompleteSpace F]
    (D : ℝ → E →L[ℝ] F) (D₀ : E₀ →L[ℝ] F₀) (Q₀ : F₀ →L[ℝ] E₀)
    (cut : ℝ → F →L[ℝ] F₀) (patch : ℝ → E₀ →L[ℝ] E)
    (merge : ℝ → F₀ →L[ℝ] F) {A B : ℝ}
    (hA : 0 ≤ A)
    (hQ : D₀.comp Q₀ = ContinuousLinearMap.id ℝ F₀)
    (hcut : ∀ᶠ R in atTop, ‖cut R‖ ≤ B)
    (hpatch : ∀ᶠ R in atTop, ‖patch R‖ ≤ A)
    (hpartition : ∀ᶠ R in atTop, (merge R).comp (cut R) = ContinuousLinearMap.id ℝ F)
    (herror : Tendsto (fun R ↦ ‖(D R).comp (patch R) - (merge R).comp D₀‖)
      atTop (𝓝 0)) :
    ∀ᶠ R in atTop, ∃ Q : F →L[ℝ] E,
      (D R).comp Q = ContinuousLinearMap.id ℝ F ∧ ‖Q‖ ≤ 2 * (A * ‖Q₀‖ * B) := by
  let S R := (patch R).comp (Q₀.comp (cut R))
  have hbound : ∀ᶠ R in atTop, ‖S R‖ ≤ A * ‖Q₀‖ * B := by
    filter_upwards [hcut, hpatch] with R hc hp
    calc
      ‖S R‖ ≤ ‖patch R‖ * (‖Q₀‖ * ‖cut R‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _))
      _ ≤ A * (‖Q₀‖ * B) := by gcongr
      _ = _ := by ring
  have herrbound : ∀ᶠ R in atTop,
      ‖(D R).comp (S R) - ContinuousLinearMap.id ℝ F‖ ≤
        ‖(D R).comp (patch R) - (merge R).comp D₀‖ * (‖Q₀‖ * B) := by
    filter_upwards [hcut, hpartition] with R hc hp
    rw [show S R = (patch R).comp (Q₀.comp (cut R)) from rfl,
      splice_defect _ _ _ _ _ _ hQ hp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by gcongr)) (norm_nonneg _))
  have herr : Tendsto (fun R ↦ ‖(D R).comp (S R) - ContinuousLinearMap.id ℝ F‖)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) herrbound
    simpa using herror.mul_const (‖Q₀‖ * B)
  exact eventually_exists_uniform_rightInverse D S hbound herr

end Splice

end JainFirst.StripGluing
