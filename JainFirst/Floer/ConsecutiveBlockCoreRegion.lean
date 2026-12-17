module

public import JainFirst.Floer.ConsecutiveBlockPlateaus
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.ConsecutiveBlockPlateaus

/-! A full-block source neighborhood lies away from every angular strip mask. -/

public noncomputable section

open Complex Set

namespace JainFirst.NativeInterface.V2

variable {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)

namespace ConsecutiveMarkBlock

/-- Every proper block has an exterior neighbor. -/
theorem exists_neighbor_of_ne_entire (B : ConsecutiveMarkBlock n)
    (hB : B ≠ entire hn) : ∃ j, B.IsNeighbor j := by
  by_cases hLeft : 0 < B.first.val
  · exact ⟨_,Or.inl (B.leftNeighbor_eq_some hLeft)⟩
  by_cases hRight : B.last.val + 1 < n
  · exact ⟨_,Or.inr (B.rightNeighbor_eq_some hRight)⟩
  exfalso
  apply hB
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    change B.first.val = 0
    omega
  · apply Fin.ext
    have h := B.last.isLt
    change B.last.val = n - 1
    omega

end ConsecutiveMarkBlock

local notation "B₀" => ConsecutiveMarkBlock.entire hn
local notation "W" => ConsecutiveMarkBlock.width (B₀) x

/-- The open disc a quarter of the total finite width around its first mark plus `i` times the width. -/
def entireBlockCore : Set ℂ :=
  Metric.ball ((x (B₀).first : ℂ) + Complex.I * (W : ℂ)) (W / 4)

theorem entireBlockCore_open : IsOpen (entireBlockCore hn x) := Metric.isOpen_ball

theorem entireBlockCore_nonempty (hW : 0 < W) : (entireBlockCore hn x).Nonempty :=
  ⟨_,Metric.mem_ball_self (by linarith)⟩

private theorem entireBlockCore_bounds {w : ℂ} (hW : 0 < W) (hw : w ∈ entireBlockCore hn x) :
    W / 2 < w.im ∧ (B₀).radius x w < 3 * W / 2 := by
  let c : ℂ := (x (B₀).first : ℂ) + Complex.I * (W : ℂ)
  have hClose : ‖w-c‖ < W / 4 := by
    simpa only [entireBlockCore,Metric.mem_ball,dist_eq_norm,c] using hw
  have hIm : c.im = W := by simp [c]
  have hBand := Complex.abs_im_le_norm (w-c)
  rw [sub_im,hIm] at hBand
  constructor
  · linarith [(abs_le.mp hBand).1]
  · have hSum : w - (x (B₀).first : ℂ) = (w-c) + Complex.I * (W : ℂ) := by
      simp only [c]
      ring
    have hT := norm_add_le (w-c) (Complex.I * (W : ℂ))
    rw [← hSum,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW] at hT
    unfold ConsecutiveMarkBlock.radius
    linarith

private theorem gap_le_entireBlockWidth (hx : Monotone x) (i j : Fin n) :
    |x j - x i| ≤ W := by
  have hMin (i : Fin n) : x (B₀).first ≤ x i := hx (by
    change 0 ≤ i.val
    exact Nat.zero_le _)
  have hMax (i : Fin n) : x i ≤ x (B₀).last := hx (by
    change i.val ≤ n-1
    have h := i.isLt
    omega)
  apply abs_le.mpr
  unfold ConsecutiveMarkBlock.width
  exact ⟨by linarith [hMin j,hMax i],by linarith [hMin i,hMax j]⟩

private theorem im_le_blockRadius (B : ConsecutiveMarkBlock n) (w : ℂ) : w.im ≤ B.radius x w := by
  have h := Complex.abs_im_le_norm (w - (x B.first : ℂ))
  simp only [sub_im,ofReal_im,sub_zero] at h
  exact (le_abs_self _).trans h

/-- On the whole interior core, the original perturbation has no angular-mask term. -/
theorem blockMask_eq_zero_on_entireBlockCore (hx : StrictMono x) (hW : 0 < W)
    {w : ℂ} (hw : w ∈ entireBlockCore hn x) (B : ConsecutiveMarkBlock n) :
    blockMask x B w = 0 := by
  obtain ⟨hIm,hRad⟩ := entireBlockCore_bounds hn x hW hw
  by_contra h
  by_cases hB : B = (B₀)
  · subst B
    have hPos : 0 < (B₀).radius x w := by
      have := im_le_blockRadius x (B₀) w
      linarith
    have hSupport := blockMask_width_lt hx hPos h
    linarith
  · obtain ⟨j,hj⟩ := B.exists_neighbor_of_ne_entire hn hB
    have hSupport := blockMask_neighbor_lt hx h hj
    have hGap := gap_le_entireBlockWidth hn x hx.monotone B.first j
    have hR := im_le_blockRadius x B w
    linarith

end JainFirst.NativeInterface.V2
