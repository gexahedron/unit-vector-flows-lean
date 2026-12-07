module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative

/-!
# Compact support of the same two translated relative directions

At each finite neck the source support is the union of two explicit compact
rectangles. The target support is the one original compact target set,
independent of neck and parameters. Every original shifted Hamiltonian
direction is in the relative range at a positive finite neck.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

/-- The same two closed source cores after translation; these may overlap. -/
def translatedClosedSourceCore (T : ℝ) : Set R2 :=
  (Icc (1 / 4 - T) (3 / 4 - T) ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) ∪
    (Icc (1 / 4 + T) (3 / 4 + T) ×ˢ Icc (1 / 4 : ℝ) (3 / 4))

theorem isCompact_translatedClosedSourceCore (T : ℝ) :
    IsCompact (translatedClosedSourceCore T) :=
  (isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)

theorem neckPerturbation_tsupport_subset [T2Space M] (hK : IsCompact K)
    (bplus bminus : Λ) (T : ℝ) :
    tsupport (neckPerturbation (Kplus.perturbation bplus)
      (Kminus.perturbation bminus) T : R2 × M → ℝ) ⊆
        translatedClosedSourceCore T ×ˢ K := by
  apply closure_minimal ?_
    ((isCompact_translatedClosedSourceCore T).prod hK).isClosed
  rintro ⟨⟨s, t⟩, x⟩ hq
  have hnonzero :
      Kplus.perturbation bplus ((s + T, t), x) ≠ 0 ∨
        Kminus.perturbation bminus ((s - T, t), x) ≠ 0 := by
    by_cases hp : Kplus.perturbation bplus ((s + T, t), x) = 0
    · refine Or.inr fun hm ↦ ?_
      exact hq (by simp only [neckPerturbation_apply, hp, hm, add_zero, mul_zero])
    · exact Or.inl hp
  rcases hnonzero with hp | hm
  · have h := Kplus.tsupport_perturbation_subset bplus (subset_closure hp)
    rw [real_closure_sourceCore_eq] at h
    exact ⟨Or.inl ⟨⟨by linarith [h.1.1.1], by linarith [h.1.1.2]⟩, h.1.2⟩, h.2⟩
  · have h := Kminus.tsupport_perturbation_subset bminus (subset_closure hm)
    rw [real_closure_sourceCore_eq] at h
    exact ⟨Or.inr ⟨⟨by linarith [h.1.1.1], by linarith [h.1.1.2]⟩, h.1.2⟩, h.2⟩

theorem neckPerturbation_hasCompactSupport [T2Space M] (hK : IsCompact K)
    (bplus bminus : Λ) (T : ℝ) :
    HasCompactSupport (neckPerturbation (Kplus.perturbation bplus)
      (Kminus.perturbation bminus) T : R2 × M → ℝ) :=
  ((isCompact_translatedClosedSourceCore T).prod hK).of_isClosed_subset
    (isClosed_tsupport _)
    (neckPerturbation_tsupport_subset Kplus Kminus hK bplus bminus T)

theorem translatedPerturbation_tsupport_subset [T2Space M] (hK : IsCompact K)
    (T : ℝ) (c : Λ × Λ) :
    tsupport (translatedPerturbation Kplus Kminus T c : R2 × M → ℝ) ⊆
      translatedClosedSourceCore T ×ˢ K :=
  neckPerturbation_tsupport_subset Kplus Kminus hK c.1 c.2 T

theorem translatedPerturbation_hasCompactSupport [T2Space M] (hK : IsCompact K)
    (T : ℝ) (c : Λ × Λ) :
    HasCompactSupport (translatedPerturbation Kplus Kminus T c : R2 × M → ℝ) :=
  neckPerturbation_hasCompactSupport Kplus Kminus hK c.1 c.2 T

/-- All actual Hamiltonians have the same compact target support, with
their original source supports translated by the chosen neck. -/
theorem translatedData_tsupport_hamiltonian [T2Space M] (hK : IsCompact K)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (bplus bminus : Λ) (T : ℝ) (c : Λ × Λ) :
    tsupport ((translatedData Kplus Kminus bplus bminus T c).hamiltonian :
      R2 × M → ℝ) ⊆ translatedClosedSourceCore T ×ˢ K := by
  have heq : ((translatedData Kplus Kminus bplus bminus T c).hamiltonian :
      R2 × M → ℝ) = fun q ↦ (-1 : ℝ) •
      neckPerturbation (Kplus.perturbation (shiftedParameter bplus T c.1))
        (Kminus.perturbation (shiftedParameter bminus T c.2)) T q := by
    funext q
    rcases q with ⟨⟨s, t⟩, x⟩
    rw [translatedData, data_hamiltonian, hZero, neckPerturbation_apply]
    simp
  rw [heq]
  exact (tsupport_smul_subset_right (fun _ : R2 × M ↦ (-1 : ℝ))
    (neckPerturbation (Kplus.perturbation (shiftedParameter bplus T c.1))
      (Kminus.perturbation (shiftedParameter bminus T c.2)) T : R2 × M → ℝ)).trans
        (neckPerturbation_tsupport_subset Kplus Kminus hK _ _ T)

theorem translatedData_hasCompactSupport_hamiltonian [T2Space M] (hK : IsCompact K)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (bplus bminus : Λ) (T : ℝ) (c : Λ × Λ) :
    HasCompactSupport ((translatedData Kplus Kminus bplus bminus T c).hamiltonian :
      R2 × M → ℝ) :=
  ((isCompact_translatedClosedSourceCore T).prod hK).of_isClosed_subset
    (isClosed_tsupport _)
    (translatedData_tsupport_hamiltonian Kplus Kminus hK hZero bplus bminus T c)

/-- Every original entering Hamiltonian direction is available at every
positive neck, on its exact translated source support. -/
theorem translatedPerturbation_left_range {T : ℝ} (hT : 0 < T) (b : Λ) :
    ∃ c : Λ × Λ, ∀ q : R2 × M,
      relativeScale T * translatedPerturbation Kplus Kminus T c q =
        shiftHamiltonian (Kplus.perturbation b) T q := by
  have hg : gate T ≠ 0 := (Real.smoothTransition.pos_of_pos hT).ne'
  have ha : relativeScale T ≠ 0 := (relativeScale_pos hT).ne'
  refine ⟨(((relativeScale T * gate T)⁻¹) • b, 0), ?_⟩
  rintro ⟨⟨s, t⟩, x⟩
  simp only [translatedPerturbation, neckPerturbation_apply,
    Kplus.perturbation_smul, Kminus.perturbation_zero, add_zero, shiftHamiltonian_apply]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero ha hg), one_mul]

/-- Every original leaving Hamiltonian direction is available independently. -/
theorem translatedPerturbation_right_range {T : ℝ} (hT : 0 < T) (b : Λ) :
    ∃ c : Λ × Λ, ∀ q : R2 × M,
      relativeScale T * translatedPerturbation Kplus Kminus T c q =
        shiftHamiltonian (Kminus.perturbation b) (-T) q := by
  have hg : gate T ≠ 0 := (Real.smoothTransition.pos_of_pos hT).ne'
  have ha : relativeScale T ≠ 0 := (relativeScale_pos hT).ne'
  refine ⟨(0, ((relativeScale T * gate T)⁻¹) • b), ?_⟩
  rintro ⟨⟨s, t⟩, x⟩
  simp only [translatedPerturbation, neckPerturbation_apply,
    Kplus.perturbation_zero, Kminus.perturbation_smul, zero_add, shiftHamiltonian_apply,
    sub_eq_add_neg]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero ha hg), one_mul]

end JainFirst.Pairwise.NativeRelativeContinuationMoving
