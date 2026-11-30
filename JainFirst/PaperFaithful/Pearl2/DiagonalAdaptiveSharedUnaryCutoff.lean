module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryCollarExclusion
public import JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase

/-! One smooth choice on the normalized unary source coordinate works for every
diagonal class and every rigid Maslov-two unary slot. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary MiddleUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k

/-- The cutoff uses the ordered input-first stereographic source coordinate.
It is independent of the diagonal class and of the critical labels. -/
def sharedUnarySourceParameter (R s : ℝ) : ℝ :=
  Real.smoothTransition (-s - R) - Real.smoothTransition (s - R)

theorem sharedUnarySourceParameter_smooth (R : ℝ) :
    ContDiff ℝ ∞ (sharedUnarySourceParameter R) := by
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem sharedUnarySourceParameter_mem (R s : ℝ) :
    sharedUnarySourceParameter R s ∈ Icc (-1 : ℝ) 1 := by
  unfold sharedUnarySourceParameter
  exact ⟨by linarith only [Real.smoothTransition.nonneg (-s - R), Real.smoothTransition.le_one (s - R)],
    by linarith only [Real.smoothTransition.le_one (-s - R), Real.smoothTransition.nonneg (s - R)]⟩

theorem sharedUnarySourceParameter_core (R s : ℝ) (hs : |s| ≤ R) :
    sharedUnarySourceParameter R s = 0 := by
  obtain ⟨ha, hb⟩ := abs_le.1 hs
  rw [sharedUnarySourceParameter, Real.smoothTransition.zero_of_nonpos (by linarith only [ha]),
    Real.smoothTransition.zero_of_nonpos (by linarith only [hb]), sub_zero]

theorem sharedUnarySourceParameter_neg (R s : ℝ) :
    sharedUnarySourceParameter R (-s) = -sharedUnarySourceParameter R s := by
  rw [sharedUnarySourceParameter, sharedUnarySourceParameter, neg_neg, neg_sub]

theorem sharedUnarySourceParameter_left (R s : ℝ) (hR : 0 ≤ R) (hs : s ≤ -R - 1) :
    sharedUnarySourceParameter R s = 1 := by
  rw [sharedUnarySourceParameter, Real.smoothTransition.one_of_one_le (by linarith only [hs]),
    Real.smoothTransition.zero_of_nonpos (by linarith only [hs, hR]), sub_zero]

theorem sharedUnarySourceParameter_right (R s : ℝ) (hR : 0 ≤ R) (hs : R + 1 ≤ s) :
    sharedUnarySourceParameter R s = -1 := by
  rw [sharedUnarySourceParameter, Real.smoothTransition.zero_of_nonpos (by linarith only [hs, hR]),
    Real.smoothTransition.one_of_one_le (by linarith only [hs]), zero_sub]

/-- A single cutoff radius excludes all adjacent rigid solutions on the
whole far source region and for all intermediate bounded shears. -/
theorem exists_sharedUnaryCutoff :
    ∃ R : ℝ, 0 < R ∧
      ∀ (i : Fin 3) (k z : Fin 4), z < k → ∀ (a : ℝ) (q : TrineLevel) (s : ℝ),
        a ∈ Icc (-1 : ℝ) 1 → R ≤ |s| →
        (sharedBinaryMove a).symm q ∈ (Φ).stableSet (p k) →
        basedBoundary i q (sourcePhase s) ∈ (Φ).unstableSet (p z) → False := by
  let J := Fin 3 × {j : Fin 4 × Fin 4 // j.2 < j.1}
  choose U hOpen hOne hExcl using
    (fun j : J ↦ sharedUnaryCollar_exclusion j.1 j.2.val.1 j.2.val.2 j.2.property)
  let V : Set Circle := ⋂ j : J, U j
  have hn : V ∈ 𝓝 (1 : Circle) := (isOpen_iInter_of_finite hOpen).mem_nhds (mem_iInter.2 hOne)
  obtain ⟨L, hL⟩ := eventually_atBot.1 (sourcePhase_tendsto_top_collision_left.eventually hn)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (sourcePhase_tendsto_top_collision_right.eventually hn)
  let R := max 1 (max (-L) T)
  have hRL : -L ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRT : T ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro i k z h a q s ha hs hI hO
  have hv : sourcePhase s ∈ V := by
    rcases le_total 0 s with hp | hp
    · rw [abs_of_nonneg hp] at hs
      exact hT s (hRT.trans hs)
    · rw [abs_of_nonpos hp] at hs
      exact hL s (by linarith only [hRL, hs])
  let j : J := (i, ⟨(k, z), h⟩)
  exact hExcl j a q (sourcePhase s) ha (mem_iInter.1 hv j) hI hO

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
