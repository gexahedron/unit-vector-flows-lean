module

public import JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! An open smooth locus for the projective continuation of a block mask. -/

open Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open ProjectiveBlock

variable {n : ℕ} (B : ConsecutiveMarkBlock n)

/-- The denominators for the actual homogeneous block formula are nonzero. -/
def projectiveBlockMaskSource : Set ((Fin n → ℂ) × ℂ) :=
  {p | radialDiff p.2 (p.1 B.first) ≠ 0 ∧ p.1 B.last ≠ 1 ∧
    ∀ j, B.IsNeighbor j → p.1 B.first ≠ p.1 j}

theorem isOpen_projectiveBlockMaskSource : IsOpen (projectiveBlockMaskSource B) := by
  let V := (Fin n → ℂ) × ℂ
  have hU (j : Fin n) : Continuous (fun q : V ↦ q.1 j) :=
    (continuous_apply j).comp continuous_fst
  have hRad : Continuous (fun q : V ↦ radialDiff q.2 (q.1 B.first)) :=
    contDiff_radialDiff.continuous.comp (continuous_snd.prodMk (hU B.first))
  have hNeighbor (j : Fin n) : IsOpen {q : V | B.IsNeighbor j → q.1 B.first ≠ q.1 j} := by
    by_cases h : B.IsNeighbor j
    · simpa only [h,true_implies] using isOpen_ne_fun (hU B.first) (hU j)
    · simp [h]
  have hEq : projectiveBlockMaskSource B =
      {q : V | radialDiff q.2 (q.1 B.first) ≠ 0} ∩
      ({q : V | q.1 B.last ≠ 1} ∩ ⋂ j, {q : V | B.IsNeighbor j → q.1 B.first ≠ q.1 j}) := by
    ext q
    simp only [projectiveBlockMaskSource,mem_inter_iff,mem_iInter]
    rfl
  rw [hEq]
  exact (isOpen_ne.preimage hRad).inter
    ((isOpen_ne.preimage (hU B.last)).inter (isOpen_iInter_of_finite hNeighbor))

theorem projectiveBlockMask_contDiffOn :
    ContDiffOn ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ projectiveBlockMask q.1 B q.2)
      (projectiveBlockMaskSource B) := by
  intro p hp
  obtain ⟨hR,hLast,hNeighbors⟩ := hp
  exact (projectiveBlockMask_contDiffAt B hR hLast hNeighbors).contDiffWithinAt

end JainFirst.NativeInterface.V2
