module

public import JainFirst.Floer.ConsecutiveBlockCoreRegion
public import JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.Floer.ConsecutiveBlockCoreRegion
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios

/-! Scalar source cutoffs for perturbations away from the forced strip data. -/

public noncomputable section

open Complex Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2

open ProjectiveBlock

variable {n : ℕ}

/-- The source coordinate scaled by the distance between the two ends of a block. -/
def blockCoreCoordinate (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℂ :=
  (w - (x B.first : ℂ)) / (B.width x : ℂ)

/-- A smooth bump about `i` with inner radius `1/8` and outer radius `1/4`. -/
def blockCoreBump (w : ℂ) : ℝ :=
  cutOff (((1 : ℝ) / 8) ^ 2) (((1 : ℝ) / 4) ^ 2) (normSq (w - Complex.I))

theorem blockCoreBump_contDiff : ContDiff ℝ ∞ blockCoreBump :=
  (cutOff_contDiff _ _).comp (contDiff_normSq.comp (contDiff_id.sub contDiff_const))

theorem blockCoreBump_one {w : ℂ} (hw : ‖w - Complex.I‖ ≤ 1 / 8) : blockCoreBump w = 1 := by
  apply cutOff_one (by norm_num)
  rw [normSq_eq_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hw

theorem blockCoreBump_support {w : ℂ} (hw : blockCoreBump w ≠ 0) : ‖w - Complex.I‖ < 1 / 4 := by
  have h := cutOff_arg_lt (by norm_num : ((1 : ℝ) / 8) ^ 2 < ((1 : ℝ) / 4) ^ 2) hw
  rw [normSq_eq_norm_sq] at h
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp h

@[simp] theorem blockCoreBump_zero : blockCoreBump 0 = 0 := by
  apply cutOff_zero (by norm_num)
  rw [zero_sub,normSq_eq_norm_sq,norm_neg,norm_I]
  norm_num

/-- Exterior factors alone preserve the same separation from adjacent excluded marks. -/
def blockExteriorWeight (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  neighborFactor x B w B.leftNeighbor * neighborFactor x B w B.rightNeighbor

theorem blockExteriorWeight_entire (hn : 1 ≤ n) (x : Fin n → ℝ) (w : ℂ) :
    blockExteriorWeight x (ConsecutiveMarkBlock.entire hn) w = 1 := by
  let B := ConsecutiveMarkBlock.entire hn
  have hl : B.leftNeighbor = none :=
    B.leftNeighbor_eq_none (congrArg Fin.val (ConsecutiveMarkBlock.entire_first hn))
  have hr : B.rightNeighbor = none := B.rightNeighbor_eq_none (by
    change n ≤ n - 1 + 1
    omega)
  change neighborFactor x B w B.leftNeighbor * neighborFactor x B w B.rightNeighbor = 1
  rw [hl,hr]
  norm_num [neighborFactor]

theorem blockExteriorWeight_neighbor_lt {x : Fin n → ℝ} {B : ConsecutiveMarkBlock n} {w : ℂ}
    (hx : StrictMono x) (h : blockExteriorWeight x B w ≠ 0) {j : Fin n} (hj : B.IsNeighbor j) :
    2 * B.radius x w < |x j - x B.first| := by
  have hg : 0 < |x j - x B.first| :=
    abs_pos.mpr (sub_ne_zero.mpr (hx.injective.ne (B.neighbor_ne_first hj)))
  have hFactor : neighborFactor x B w (some j) ≠ 0 := by
    intro hz
    apply h
    rcases hj with hl | hr
    · simp [blockExteriorWeight,hl,hz]
    · simp [blockExteriorWeight,hr,hz]
  have hRatio := cutOff_arg_lt (by norm_num : ((4 : ℝ) / 9) ^ 2 < ((1 : ℝ) / 2) ^ 2) hFactor
  rw [B.radiusSq_eq,← sq_abs (x j - x B.first),div_lt_iff₀ (pow_pos hg 2)] at hRatio
  have hS : B.radius x w ^ 2 < (|x j - x B.first| / 2) ^ 2 := by nlinarith
  have h' : B.radius x w < |x j - x B.first| / 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hS
  linarith

theorem blockExteriorWeight_zero_on_entireBlockCore (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (hWidth : 0 < (ConsecutiveMarkBlock.entire hn).width x)
    {w : ℂ} (hw : w ∈ entireBlockCore hn x) (B : ConsecutiveMarkBlock n)
    (hB : B ≠ ConsecutiveMarkBlock.entire hn) : blockExteriorWeight x B w = 0 := by
  by_contra h
  obtain ⟨j,hj⟩ := B.exists_neighbor_of_ne_entire hn hB
  have hGap := gap_le_entireBlockWidth hn x hx.monotone B.first j
  have hNear := blockExteriorWeight_neighbor_lt hx h hj
  have hIm := (entireBlockCore_bounds hn x hWidth hw).1
  have hR := im_le_blockRadius x B w
  linarith

/-- The extra Hamiltonian vanishes wherever a prescribed angular mask is one. -/
def blockFreeWeight (x : Fin n → ℝ) (w : ℂ) : ℝ :=
  ∏ B : ConsecutiveMarkBlock n, (1 - blockMask x B w)

theorem blockFreeWeight_eq_zero {x : Fin n → ℝ} {w : ℂ} (B : ConsecutiveMarkBlock n)
    (h : blockMask x B w = 1) : blockFreeWeight x w = 0 := by
  unfold blockFreeWeight
  exact Finset.prod_eq_zero (Finset.mem_univ B) (by rw [h,sub_self])

theorem blockFreeWeight_one_on_entireBlockCore (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (hWidth : 0 < (ConsecutiveMarkBlock.entire hn).width x)
    {w : ℂ} (hw : w ∈ entireBlockCore hn x) : blockFreeWeight x w = 1 := by
  unfold blockFreeWeight
  exact Finset.prod_eq_one (fun B _ ↦ by rw [blockMask_eq_zero_on_entireBlockCore hn x hx hWidth hw B,sub_zero])

/-- The block's scaled coordinate with homogeneous mark parameters. -/
def projectiveBlockCoreCoordinate (u : Fin n → ℂ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℂ :=
  radialDiff w (u B.first) * denominator (u B.last) / markDiff (u B.first) (u B.last)

theorem projectiveBlockCoreCoordinate_real (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    projectiveBlockCoreCoordinate (fun j ↦ realBoundaryPoint (x j)) B w =
      blockCoreCoordinate x B w := by
  unfold projectiveBlockCoreCoordinate blockCoreCoordinate
  rw [radialDiff_real,markDiff_real,mul_assoc]
  have hD := mul_ne_zero (denominator_real_ne (x B.first)) (denominator_real_ne (x B.last))
  rw [mul_div_mul_right _ _ hD]
  rfl

end JainFirst.NativeInterface.V2
