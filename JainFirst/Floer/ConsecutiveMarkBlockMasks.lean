module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Smooth affine-invariant masks for consecutive marked input blocks. -/

public noncomputable section

open Complex Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

/-- A consecutive nonempty block is specified by its first and last ordered marks. -/
abbrev ConsecutiveMarkBlock (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

namespace ConsecutiveMarkBlock

variable {n : ℕ} (B : ConsecutiveMarkBlock n)

def first : Fin n := B.val.1

def last : Fin n := B.val.2

theorem first_le_last : B.first ≤ B.last := B.property

def leftNeighbor : Option (Fin n) :=
  if h : 0 < B.first.val then some ⟨B.first.val - 1,by omega⟩ else none

def rightNeighbor : Option (Fin n) :=
  if h : B.last.val + 1 < n then some ⟨B.last.val + 1,h⟩ else none

theorem leftNeighbor_eq_some (h : 0 < B.first.val) :
    B.leftNeighbor = some ⟨B.first.val - 1,by omega⟩ := by
  rw [leftNeighbor,dite_eq_left h]

theorem leftNeighbor_eq_none (h : B.first.val = 0) : B.leftNeighbor = none := by
  rw [leftNeighbor,dite_eq_right (by omega : ¬ 0 < B.first.val)]

theorem rightNeighbor_eq_some (h : B.last.val + 1 < n) :
    B.rightNeighbor = some ⟨B.last.val + 1,h⟩ := by
  rw [rightNeighbor,dite_eq_left h]

theorem rightNeighbor_eq_none (h : n ≤ B.last.val + 1) : B.rightNeighbor = none := by
  rw [rightNeighbor,dite_eq_right (not_lt.mpr h)]

theorem leftNeighbor_lt {j : Fin n} (h : B.leftNeighbor = some j) : j < B.first := by
  unfold leftNeighbor at h
  split at h
  · rename_i hj
    have he := Option.some.inj h
    subst j
    change B.first.val - 1 < B.first.val
    omega
  · cases h

theorem last_lt_rightNeighbor {j : Fin n} (h : B.rightNeighbor = some j) : B.last < j := by
  unfold rightNeighbor at h
  split at h
  · have he := Option.some.inj h
    subst j
    change B.last.val < B.last.val + 1
    omega
  · cases h

/-- The only exterior marks used by the mask are the immediately adjacent ones. -/
def IsNeighbor (j : Fin n) : Prop := B.leftNeighbor = some j ∨ B.rightNeighbor = some j

theorem neighbor_ne_first {j : Fin n} (hj : B.IsNeighbor j) : j ≠ B.first := by
  rcases hj with h | h
  · exact (B.leftNeighbor_lt h).ne
  · exact (B.first_le_last.trans_lt (B.last_lt_rightNeighbor h)).ne'

def width (x : Fin n → ℝ) : ℝ := x B.last - x B.first

theorem width_nonneg {x : Fin n → ℝ} (hx : Monotone x) : 0 ≤ B.width x :=
  sub_nonneg.mpr (hx B.first_le_last)

/-- The distance from the left mark, used for both exterior comparisons. -/
def radius (x : Fin n → ℝ) (w : ℂ) : ℝ := ‖w - (x B.first : ℂ)‖

def radiusSq (x : Fin n → ℝ) (w : ℂ) : ℝ := normSq (w - (x B.first : ℂ))

theorem radiusSq_eq (x : Fin n → ℝ) (w : ℂ) : B.radiusSq x w = (B.radius x w) ^ 2 :=
  normSq_eq_norm_sq _

end ConsecutiveMarkBlock

variable {n : ℕ}

private def cutOff (a b t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - a) / (b - a))

private theorem cutOff_nonneg (a b t : ℝ) : 0 ≤ cutOff a b t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private theorem cutOff_le_one (a b t : ℝ) : cutOff a b t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

private theorem cutOff_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : cutOff a b t = 1 := by
  unfold cutOff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le),sub_zero]

private theorem cutOff_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : cutOff a b t = 0 := by
  unfold cutOff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)),sub_self]

private theorem cutOff_arg_lt {a b t : ℝ} (hab : a < b) (ht : cutOff a b t ≠ 0) : t < b := by
  exact lt_of_not_ge (fun h ↦ ht (cutOff_zero hab h))

private theorem cutOff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (cutOff a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private def widthFactor (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  cutOff (((8 : ℝ) / 15) ^ 2) (((2 : ℝ) / 3) ^ 2)
    ((B.width x) ^ 2 / B.radiusSq x w)

private def neighborFactor (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ)
    (j : Option (Fin n)) : ℝ :=
  j.elim 1 (fun i ↦ cutOff (((4 : ℝ) / 9) ^ 2) (((1 : ℝ) / 2) ^ 2)
    (B.radiusSq x w / (x i - x B.first)^2))

/-- The exact annular cutoff for a block, with each missing exterior factor set to one. -/
def blockMask (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  widthFactor x B w * neighborFactor x B w B.leftNeighbor * neighborFactor x B w B.rightNeighbor

private theorem neighborFactor_nonneg (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) (j : Option (Fin n)) :
    0 ≤ neighborFactor x B w j := by
  cases j
  · exact zero_le_one
  · exact cutOff_nonneg _ _ _

private theorem neighborFactor_le_one (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) (j : Option (Fin n)) :
    neighborFactor x B w j ≤ 1 := by
  cases j
  · exact le_rfl
  · exact cutOff_le_one _ _ _

theorem blockMask_nonneg (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : 0 ≤ blockMask x B w :=
  mul_nonneg (mul_nonneg (cutOff_nonneg _ _ _) (neighborFactor_nonneg x B w B.leftNeighbor))
    (neighborFactor_nonneg x B w B.rightNeighbor)

theorem blockMask_le_one (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : blockMask x B w ≤ 1 := by
  unfold blockMask
  have hW : widthFactor x B w ≤ 1 := cutOff_le_one _ _ _
  have hLeft : widthFactor x B w * neighborFactor x B w B.leftNeighbor ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hW (neighborFactor_le_one x B w B.leftNeighbor)
      (neighborFactor_nonneg x B w B.leftNeighbor) (zero_le_one : (0 : ℝ) ≤ 1)
  simpa only [one_mul] using mul_le_mul hLeft (neighborFactor_le_one x B w B.rightNeighbor)
    (neighborFactor_nonneg x B w B.rightNeighbor) (zero_le_one : (0 : ℝ) ≤ 1)

/-- A nonzero block weight is radially beyond its constituent marks. -/
theorem blockMask_width_lt {x : Fin n → ℝ} {B : ConsecutiveMarkBlock n} {w : ℂ}
    (hx : StrictMono x) (hr : 0 < B.radius x w) (h : blockMask x B w ≠ 0) :
    (3 / 2 : ℝ) * B.width x < B.radius x w := by
  have hWidth : widthFactor x B w ≠ 0 := by
    intro hz
    exact h (by simp [blockMask,hz])
  have hRatio := cutOff_arg_lt (by norm_num : (((8 : ℝ) / 15) ^ 2) < (((2 : ℝ) / 3) ^ 2)) hWidth
  rw [B.radiusSq_eq,div_lt_iff₀ (pow_pos hr 2)] at hRatio
  have hW := B.width_nonneg hx.monotone
  have hS : B.width x ^ 2 < (((2 : ℝ) / 3) * B.radius x w)^2 := by nlinarith
  have hB := (sq_lt_sq₀ hW (by positivity : 0 ≤ ((2 : ℝ) / 3) * B.radius x w)).mp hS
  linarith

/-- A nonzero block weight is strictly inside half the distance to each adjacent exterior mark. -/
theorem blockMask_neighbor_lt {x : Fin n → ℝ} {B : ConsecutiveMarkBlock n} {w : ℂ}
    (hx : StrictMono x) (h : blockMask x B w ≠ 0) {j : Fin n} (hj : B.IsNeighbor j) :
    2 * B.radius x w < |x j - x B.first| := by
  have hFactor : neighborFactor x B w (some j) ≠ 0 := by
    intro hz
    apply h
    rcases hj with hl | hr
    · simp [blockMask,hl,hz]
    · simp [blockMask,hr,hz]
  have hRatio := cutOff_arg_lt (by norm_num : (((4 : ℝ) / 9) ^ 2) < (((1 : ℝ) / 2) ^ 2)) hFactor
  rw [B.radiusSq_eq, ← sq_abs (x j - x B.first),
    div_lt_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr (hx.injective.ne (B.neighbor_ne_first hj)))) 2)] at hRatio
  have hS : B.radius x w ^ 2 < (((1 : ℝ)/2) * |x j - x B.first|)^2 := by nlinarith
  have hR : 0 ≤ B.radius x w := norm_nonneg _
  have hB := (sq_lt_sq₀ hR (by positivity : 0 ≤ ((1 : ℝ) / 2) * |x j - x B.first|)).mp hS
  linarith

/-- The prescribed annulus lies in the literal unit plateau. -/
theorem blockMask_one {x : Fin n → ℝ} {B : ConsecutiveMarkBlock n} {w : ℂ}
    (hx : StrictMono x) (hr : 0 < B.radius x w)
    (hWidth : B.width x ≤ (8 / 15 : ℝ) * B.radius x w)
    (hNear : ∀ j, B.IsNeighbor j → B.radius x w ≤ (4 / 9 : ℝ) * |x j - x B.first|) :
    blockMask x B w = 1 := by
  have hLower : widthFactor x B w = 1 := by
    apply cutOff_one (by norm_num)
    rw [B.radiusSq_eq, div_le_iff₀ (pow_pos hr 2)]
    have hS := (sq_le_sq₀ (B.width_nonneg hx.monotone) (by positivity)).mpr hWidth
    nlinarith
  have hUpper (j : Fin n) (hj : B.IsNeighbor j) : neighborFactor x B w (some j) = 1 := by
    apply cutOff_one (by norm_num)
    rw [B.radiusSq_eq, ← sq_abs (x j - x B.first),
      div_le_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr (hx.injective.ne (B.neighbor_ne_first hj)))) 2)]
    have hS := (sq_le_sq₀ (show 0 ≤ B.radius x w from norm_nonneg _) (by positivity)).mpr (hNear j hj)
    nlinarith
  have hL : neighborFactor x B w B.leftNeighbor = 1 := by
    cases h : B.leftNeighbor with
    | none => rfl
    | some j => exact hUpper j (Or.inl h)
  have hR : neighborFactor x B w B.rightNeighbor = 1 := by
    cases h : B.rightNeighbor with
    | none => rfl
    | some j => exact hUpper j (Or.inr h)
  simp only [blockMask,hLower,hL,hR,one_mul]

/-- The mask is jointly smooth in the actual finite mark coordinates and
source point, including the real boundary between marked points. -/
theorem blockMask_contDiffAt (B : ConsecutiveMarkBlock n) {p : (Fin n → ℝ) × ℂ}
    (hx : StrictMono p.1) (hw : p.2 ≠ (p.1 B.first : ℂ)) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ blockMask q.1 B q.2) p := by
  have hX (i : Fin n) : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ q.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst
  have hNorm : ContDiff ℝ ∞ (normSq : ℂ → ℝ) := by
    have he : (fun w : ℂ ↦ reCLM w * reCLM w + imCLM w * imCLM w) = normSq := by
      funext w
      simp only [normSq_apply,reCLM_apply,imCLM_apply]
    rw [← he]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  have hSq : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ B.radiusSq q.1 q.2) :=
    hNorm.comp (contDiff_snd.sub (ofRealCLM.contDiff.comp (hX B.first)))
  have hSqPos : B.radiusSq p.1 p.2 ≠ 0 := by
    rw [B.radiusSq_eq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))
  have hW : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ B.width q.1 ^ 2) :=
    ((hX B.last).sub (hX B.first)).pow 2
  have hL : ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ widthFactor q.1 B q.2) p :=
    (cutOff_contDiff _ _).contDiffAt.comp p (hW.contDiffAt.div hSq.contDiffAt hSqPos)
  have hN (j : Option (Fin n)) (hj : ∀ i, j = some i → i ≠ B.first) :
      ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ neighborFactor q.1 B q.2 j) p := by
    cases j with
    | none => exact contDiffAt_const
    | some i =>
      have hg : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ (q.1 i - q.1 B.first)^2) :=
        ((hX i).sub (hX B.first)).pow 2
      have h0 : (p.1 i - p.1 B.first)^2 ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr (hx.injective.ne (hj i rfl)))
      exact (cutOff_contDiff _ _).contDiffAt.comp p (hSq.contDiffAt.div hg.contDiffAt h0)
  exact (hL.mul (hN _ (fun _ h ↦ B.neighbor_ne_first (Or.inl h)))).mul
    (hN _ (fun _ h ↦ B.neighbor_ne_first (Or.inr h)))

/-- Positive affine changes preserve the full cutoff, with its exact plateau and transition. -/
theorem blockMask_affine (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) {a : ℝ}
    (ha : 0 < a) (c : ℝ) :
    blockMask (fun i ↦ a * x i + c) B ((a : ℂ) * w + (c : ℂ)) = blockMask x B w := by
  let y (i : Fin n) := a * x i + c
  let v := (a : ℂ) * w + (c : ℂ)
  have hDelta (j : Fin n) : y j - y B.first = a * (x j - x B.first) := by unfold y; ring
  have hW : B.width y = a * B.width x := hDelta B.last
  have hR : B.radiusSq y v = a^2 * B.radiusSq x w := by
    rw [B.radiusSq_eq,B.radiusSq_eq]
    have he : v - (y B.first : ℂ) = (a : ℂ) * (w - (x B.first : ℂ)) := by
      unfold v y
      push_cast
      ring
    unfold ConsecutiveMarkBlock.radius
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
  have haSq : a^2 ≠ 0 := pow_ne_zero _ ha.ne'
  have hL : widthFactor y B v = widthFactor x B w := by
    unfold widthFactor
    rw [hW,hR,mul_pow,mul_div_mul_left _ _ haSq]
  have hN (j : Option (Fin n)) : neighborFactor y B v j = neighborFactor x B w j := by
    cases j with
    | none => rfl
    | some i =>
      unfold neighborFactor
      dsimp only [Option.elim]
      rw [hR,hDelta,mul_pow,mul_div_mul_left _ _ haSq]
  change blockMask y B v = blockMask x B w
  simp only [blockMask,hL,hN]

end JainFirst.NativeInterface.V2
