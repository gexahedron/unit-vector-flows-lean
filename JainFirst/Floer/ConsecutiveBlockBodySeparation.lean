module

public import JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockCoreRegion
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation

/-! An actual source point has at most one body profile or angular strip profile. -/

open Complex Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {x : Fin n → ℝ} {w : ℂ} {A B C : ConsecutiveMarkBlock n}

theorem blockBodyWeight_width_lt_two_im (hx : StrictMono x) (hB : blockBodyWeight x B w ≠ 0) :
    B.width x < 2 * w.im := (blockBodyWeight_support hx hB).2.1

theorem blockBodyWeight_radius_lt (hx : StrictMono x) (hB : blockBodyWeight x B w ≠ 0) :
    B.radius x w < (5 / 4 : ℝ) * B.width x := by
  have h := blockBodyWeight_support hx hB
  have hSq : B.radius x w ^ 2 < ((5 / 4 : ℝ) * B.width x) ^ 2 := by
    nlinarith only [h.2.2.2]
  have hR : 0 ≤ B.radius x w := norm_nonneg _
  exact (sq_lt_sq₀ hR (mul_nonneg (by norm_num : 0 ≤ (5 / 4 : ℝ)) h.1.le)).1 hSq

theorem blockBodyWeight_exterior_lt (hx : StrictMono x) (hB : blockBodyWeight x B w ≠ 0)
    {j : Fin n} (hj : j ∉ Icc B.first B.last) :
    2 * B.radius x w < |x j - x B.first| := by
  have hExt : blockExteriorWeight x B w ≠ 0 := fun hz ↦ hB (by rw [blockBodyWeight,hz,zero_mul])
  obtain ⟨i,hi,hGap⟩ := B.exists_neighbor_dist_le hx.monotone hj
  exact (blockExteriorWeight_neighbor_lt hx hExt hi).trans_le hGap

private theorem blockRadius_le_add_gap (x : Fin n → ℝ) (B C : ConsecutiveMarkBlock n) (w : ℂ) :
    B.radius x w ≤ C.radius x w + |x C.first - x B.first| := by
  unfold ConsecutiveMarkBlock.radius
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  have h : w - (x B.first : ℂ) = (w - (x C.first : ℂ)) + ((x C.first : ℂ) - (x B.first : ℂ)) := by ring
  rw [h]
  exact norm_add_le _ _

private theorem exteriorRadius_conflict {B C : ConsecutiveMarkBlock n}
    (hBC : 2 * B.radius x w < |x C.first - x B.first|)
    (hCB : 2 * C.radius x w < |x B.first - x C.first|) : False := by
  have hGap : |x C.first - x B.first| ≤ B.radius x w + C.radius x w := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
    have h : (x C.first : ℂ) - (x B.first : ℂ) = (w - (x B.first : ℂ)) - (w - (x C.first : ℂ)) := by ring
    rw [h]
    exact norm_sub_le _ _
  rw [abs_sub_comm (x B.first) (x C.first)] at hCB
  linarith only [hGap,hBC,hCB]

private theorem bodyMasks_first_not_lt {B C : ConsecutiveMarkBlock n} (hx : StrictMono x)
    (hB : blockBodyWeight x B w ≠ 0) (hC : blockBodyWeight x C w ≠ 0) :
    ¬ B.first < C.first := by
  intro hFirst
  have hOutB : B.first ∉ Icc C.first C.last := fun hb ↦ hFirst.not_ge hb.1
  have hC' := blockBodyWeight_exterior_lt hx hC hOutB
  by_cases hIn : C.first ≤ B.last
  · rw [abs_of_nonpos (sub_nonpos.mpr (hx.monotone hFirst.le)),neg_sub] at hC'
    have hGap : x C.first - x B.first ≤ B.width x := sub_le_sub_right (hx.monotone hIn) _
    linarith only [hC',hGap,blockBodyWeight_width_lt_two_im hx hB,im_le_blockRadius x C w]
  · have hOutC : C.first ∉ Icc B.first B.last := fun hc ↦ hIn hc.2
    exact exteriorRadius_conflict (blockBodyWeight_exterior_lt hx hB hOutC) hC'

private theorem bodyMasks_last_not_lt {B C : ConsecutiveMarkBlock n} (hx : StrictMono x)
    (hB : blockBodyWeight x B w ≠ 0) (hC : blockBodyWeight x C w ≠ 0)
    (hFirst : B.first = C.first) : ¬ B.last < C.last := by
  intro hLast
  have hOut : C.last ∉ Icc B.first B.last := fun h ↦ hLast.not_ge h.2
  have hExt := blockBodyWeight_exterior_lt hx hB hOut
  rw [hFirst,abs_of_nonneg (sub_nonneg.mpr (hx.monotone C.first_le_last))] at hExt
  change 2 * B.radius x w < C.width x at hExt
  linarith only [hExt,blockBodyWeight_width_lt_two_im hx hC,im_le_blockRadius x B w]

/-- Two positive-area body bumps can meet only when their full marked blocks coincide. -/
theorem blockBodyWeight_eq_zero_of_ne_active (hx : StrictMono x) (hBC : B ≠ C)
    (hB : blockBodyWeight x B w ≠ 0) : blockBodyWeight x C w = 0 := by
  by_contra hC
  have hFirst : B.first = C.first := le_antisymm
    (le_of_not_gt (bodyMasks_first_not_lt hx hC hB)) (le_of_not_gt (bodyMasks_first_not_lt hx hB hC))
  have hLast : B.last = C.last := le_antisymm
    (le_of_not_gt (bodyMasks_last_not_lt hx hC hB hFirst.symm))
    (le_of_not_gt (bodyMasks_last_not_lt hx hB hC hFirst))
  exact hBC (Subtype.ext (Prod.ext hFirst hLast))

/-- A body perturbation is supported entirely away from every nonzero angular term. -/
theorem blockMask_eq_zero_of_body_active (hx : StrictMono x) (hB : blockBodyWeight x B w ≠ 0) :
    blockMask x A w = 0 := by
  by_contra hA
  have hHeight := blockBodyWeight_width_lt_two_im hx hB
  have hWidth : 0 ≤ B.width x := B.width_nonneg hx.monotone
  have hIm : 0 < w.im := by linarith only [hHeight,hWidth]
  have hRad : 0 < A.radius x w := hIm.trans_le (im_le_blockRadius x A w)
  have hAngle := blockMask_width_lt hx hRad hA
  rcases lt_trichotomy A.first B.first with hFirst | hFirst | hFirst
  · have hOutA : A.first ∉ Icc B.first B.last := fun ha ↦ hFirst.not_ge ha.1
    have hExt := blockBodyWeight_exterior_lt hx hB hOutA
    by_cases hIn : B.first ≤ A.last
    · have hGap₀ : 0 ≤ x B.first - x A.first := sub_nonneg.mpr (hx.monotone hFirst.le)
      rw [abs_of_nonpos (sub_nonpos.mpr (hx.monotone hFirst.le)),neg_sub] at hExt
      have hGap : x B.first - x A.first ≤ A.width x := sub_le_sub_right (hx.monotone hIn) _
      have hT := blockRadius_le_add_gap x A B w
      rw [abs_of_nonneg hGap₀] at hT
      linarith only [hAngle,hExt,hGap,hT]
    · have hOutB : B.first ∉ Icc A.first A.last := fun hb ↦ hIn hb.2
      exact exteriorRadius_conflict (blockMask_exterior_lt hx hA hOutB) hExt
  · by_cases hIn : B.last ≤ A.last
    · have hW : B.width x ≤ A.width x := by
        unfold ConsecutiveMarkBlock.width
        rw [hFirst]
        exact sub_le_sub_right (hx.monotone hIn) _
      have hR : A.radius x w = B.radius x w := by rw [ConsecutiveMarkBlock.radius,ConsecutiveMarkBlock.radius,hFirst]
      rw [hR] at hAngle
      linarith only [hAngle,blockBodyWeight_radius_lt hx hB,hW,hWidth]
    · have hOut : B.last ∉ Icc A.first A.last := fun h ↦ hIn h.2
      have hExt := blockMask_exterior_lt hx hA hOut
      rw [hFirst,abs_of_nonneg (sub_nonneg.mpr (hx.monotone B.first_le_last))] at hExt
      change 2 * A.radius x w < B.width x at hExt
      linarith only [hExt,hHeight,im_le_blockRadius x A w]
  · have hOutB : B.first ∉ Icc A.first A.last := fun hb ↦ hFirst.not_ge hb.1
    have hExt := blockMask_exterior_lt hx hA hOutB
    by_cases hIn : A.first ≤ B.last
    · rw [abs_of_nonpos (sub_nonpos.mpr (hx.monotone hFirst.le)),neg_sub] at hExt
      have hGap : x A.first - x B.first ≤ B.width x := sub_le_sub_right (hx.monotone hIn) _
      linarith only [hExt,hGap,hHeight,im_le_blockRadius x A w]
    · have hOutA : A.first ∉ Icc B.first B.last := fun ha ↦ hIn ha.2
      exact exteriorRadius_conflict hExt (blockBodyWeight_exterior_lt hx hB hOutA)

end JainFirst.NativeInterface.V2

