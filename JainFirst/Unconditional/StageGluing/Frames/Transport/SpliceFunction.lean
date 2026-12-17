module

public import JainFirst.Unconditional.StageGluing.Frames.Transport.FrameAlgebra
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The splice function

For a position `x`, two candidate tangent vectors `a`, `b` and a cutoff value `β`, the blend
`w = (1 - β) a + β b` is projected orthogonally to `x` and normalized; with the fixed orthonormal
pair `(c, f)` the splice frame is `Frame(x, ν(w - (w·x) x)) · Frame(c, f)ᵀ`. It is smooth where the
projection is not small, equals `L` at `(L c, L f, ·, 0)` and `(L c, ·, L f, 1)` for a rotation `L`,
is uniformly close to the identity near `(c, f, f, β)`, and has bounded first derivative on every
bounded set where the projection stays away from zero.
-/

@[expose] public noncomputable section

open Matrix Metric Set
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Position, the two candidate tangent vectors, and the cutoff value. -/
abbrev SpliceInput := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ

/-- The blended candidate `(1 - β) a + β b`. -/
def spliceMix (p : SpliceInput) : R³ := (1 - p.2.2.2) • p.2.1 + p.2.2.2 • p.2.2.1

/-- Its projection orthogonal to the position. -/
def spliceBlend (p : SpliceInput) : R³ := spliceMix p - (spliceMix p ⬝ᵥ p.1) • p.1

/-- The splice frame. -/
def spliceFrame (c f : R³) (p : SpliceInput) : M₃ :=
  frameMatrix p.1 (unitNormalize (spliceBlend p)) * (frameMatrix c f)ᵀ

/-- Where the projected blend is not small. -/
def spliceOpen : Set SpliceInput := {p | 1 / 8 < spliceBlend p ⬝ᵥ spliceBlend p}

theorem contDiff_spliceMix : ContDiff ℝ ∞ spliceMix := by
  unfold spliceMix
  fun_prop

private theorem contDiff_dot {f g : SpliceInput → R³} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun p ↦ f p ⬝ᵥ g p) := by
  simp only [dotProduct]
  exact ContDiff.sum fun i _ ↦ (contDiff_pi.1 hf i).mul (contDiff_pi.1 hg i)

theorem contDiff_spliceBlend : ContDiff ℝ ∞ spliceBlend :=
  contDiff_spliceMix.sub ((contDiff_dot contDiff_spliceMix contDiff_fst).smul contDiff_fst)

theorem continuous_spliceBlend_dot : Continuous (fun p ↦ spliceBlend p ⬝ᵥ spliceBlend p) :=
  (contDiff_dot contDiff_spliceBlend contDiff_spliceBlend).continuous

theorem isOpen_spliceOpen : IsOpen spliceOpen :=
  isOpen_lt continuous_const continuous_spliceBlend_dot

theorem contDiffOn_unitNormalize_spliceBlend :
    ContDiffOn ℝ ∞ (fun p ↦ unitNormalize (spliceBlend p)) spliceOpen := by
  have hd := (contDiff_dot contDiff_spliceBlend contDiff_spliceBlend).contDiffOn
    (s := spliceOpen)
  have hpos : ∀ p ∈ spliceOpen, 0 < spliceBlend p ⬝ᵥ spliceBlend p := fun p hp ↦
    lt_trans (by norm_num) hp
  have hs := hd.sqrt (fun p hp ↦ (hpos p hp).ne')
  have hi := hs.inv (fun p hp ↦ (Real.sqrt_pos.2 (hpos p hp)).ne')
  exact hi.smul contDiff_spliceBlend.contDiffOn

theorem contDiffOn_spliceFrame (c f : R³) : ContDiffOn ℝ ∞ (spliceFrame c f) spliceOpen :=
  (contDiff_frameMatrix.comp_contDiffOn
    (contDiffOn_fst.prodMk contDiffOn_unitNormalize_spliceBlend)).mul contDiffOn_const

theorem differentiableAt_spliceFrame (c f : R³) {p : SpliceInput} (hp : p ∈ spliceOpen) :
    DifferentiableAt ℝ (spliceFrame c f) p :=
  ((contDiffOn_spliceFrame c f).contDiffAt (isOpen_spliceOpen.mem_nhds hp)).differentiableAt
    (by simp)

theorem dotProduct_spliceBlend_self {p : SpliceInput} (hx : p.1 ⬝ᵥ p.1 = 1) :
    p.1 ⬝ᵥ spliceBlend p = 0 := by
  rw [spliceBlend, dotProduct_sub, dotProduct_smul, hx, smul_eq_mul, mul_one, dotProduct_comm,
    sub_self]

theorem spliceFrame_mem {c f : R³} (hc : c ⬝ᵥ c = 1) (hf : f ⬝ᵥ f = 1) (hcf : c ⬝ᵥ f = 0)
    {p : SpliceInput} (hx : p.1 ⬝ᵥ p.1 = 1) (hb : spliceBlend p ⬝ᵥ spliceBlend p ≠ 0) :
    spliceFrame c f p ∈ SO₃ := by
  have horth : p.1 ⬝ᵥ unitNormalize (spliceBlend p) = 0 := by
    rw [dotProduct_unitNormalize, dotProduct_spliceBlend_self hx, mul_zero]
  exact Submonoid.mul_mem _
    (frameMatrix_mem hx (unitNormalize_dotProduct_self hb) horth)
    (transpose_mem_of_mem (frameMatrix_mem hc hf hcf))

theorem spliceFrame_mulVec {c f : R³} (hc : c ⬝ᵥ c = 1) (hcf : c ⬝ᵥ f = 0) (p : SpliceInput) :
    spliceFrame c f p *ᵥ c = p.1 := by
  rw [spliceFrame, ← Matrix.mulVec_mulVec, frameMatrix_transpose_mulVec_self hc hcf,
    frameMatrix_mulVec_e₀]

theorem spliceBlend_left {L : M₃} (hL : L ∈ SO₃) {c f : R³} (hcf : c ⬝ᵥ f = 0) (b : R³) :
    spliceBlend (L *ᵥ c, L *ᵥ f, b, 0) = L *ᵥ f := by
  have hd : (L *ᵥ f) ⬝ᵥ (L *ᵥ c) = 0 := by
    rw [mulVec_dotProduct_mulVec_of_mem hL, dotProduct_comm, hcf]
  simp [spliceBlend, spliceMix, hd]

theorem spliceBlend_right {L : M₃} (hL : L ∈ SO₃) {c f : R³} (hcf : c ⬝ᵥ f = 0) (a : R³) :
    spliceBlend (L *ᵥ c, a, L *ᵥ f, 1) = L *ᵥ f := by
  have hd : (L *ᵥ f) ⬝ᵥ (L *ᵥ c) = 0 := by
    rw [mulVec_dotProduct_mulVec_of_mem hL, dotProduct_comm, hcf]
  simp [spliceBlend, spliceMix, hd]

theorem spliceFrame_left {L : M₃} (hL : L ∈ SO₃) {c f : R³} (hc : c ⬝ᵥ c = 1)
    (hf : f ⬝ᵥ f = 1) (hcf : c ⬝ᵥ f = 0) (b : R³) :
    spliceFrame c f (L *ᵥ c, L *ᵥ f, b, 0) = L := by
  have hu : (L *ᵥ f) ⬝ᵥ (L *ᵥ f) = 1 := by rw [mulVec_dotProduct_mulVec_of_mem hL, hf]
  rw [spliceFrame, spliceBlend_left hL hcf, unitNormalize_of_dotProduct_self hu]
  exact frameMatrix_mulVec_mul_transpose hL hc hf hcf

theorem spliceFrame_right {L : M₃} (hL : L ∈ SO₃) {c f : R³} (hc : c ⬝ᵥ c = 1)
    (hf : f ⬝ᵥ f = 1) (hcf : c ⬝ᵥ f = 0) (a : R³) :
    spliceFrame c f (L *ᵥ c, a, L *ᵥ f, 1) = L := by
  have hu : (L *ᵥ f) ⬝ᵥ (L *ᵥ f) = 1 := by rw [mulVec_dotProduct_mulVec_of_mem hL, hf]
  rw [spliceFrame, spliceBlend_right hL hcf, unitNormalize_of_dotProduct_self hu]
  exact frameMatrix_mulVec_mul_transpose hL hc hf hcf

/-- Bounded first derivative on bounded inputs whose projected blend is not small. -/
theorem exists_spliceFrame_fderiv_bound (c f : R³) :
    ∃ C : ℝ, ∀ p : SpliceInput, ‖p‖ ≤ 1 → 1 / 4 ≤ spliceBlend p ⬝ᵥ spliceBlend p →
      ‖fderiv ℝ (spliceFrame c f) p‖ ≤ C := by
  have hP : ProperSpace SpliceInput := inferInstance
  let K : Set SpliceInput := closedBall 0 1 ∩ {p | 1 / 4 ≤ spliceBlend p ⬝ᵥ spliceBlend p}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_spliceBlend_dot)
  have hKO : K ⊆ spliceOpen := fun p hp ↦
    show (1 : ℝ) / 8 < spliceBlend p ⬝ᵥ spliceBlend p from lt_of_lt_of_le (by norm_num) hp.2
  have hcont := ((contDiffOn_spliceFrame c f).continuousOn_fderiv_of_isOpen isOpen_spliceOpen
    (by simp)).mono hKO
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨C, fun p hp hb ↦ hC p ⟨mem_closedBall_zero_iff.2 hp, hb⟩⟩

/-- Near `(c, f, f, β)` the projected blend is not small and the splice frame is close to the
identity. -/
theorem exists_splice_window {c f : R³} (hc : c ⬝ᵥ c = 1) (hf : f ⬝ᵥ f = 1) (hcf : c ⬝ᵥ f = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ p : SpliceInput, ‖p.1 - c‖ ≤ δ → ‖p.2.1 - f‖ ≤ δ → ‖p.2.2.1 - f‖ ≤ δ →
      p.2.2.2 ∈ Icc (0 : ℝ) 1 →
      1 / 4 ≤ spliceBlend p ⬝ᵥ spliceBlend p ∧ ‖spliceFrame c f p - 1‖ ≤ ε := by
  let g : ℝ → SpliceInput := fun β ↦ (c, f, f, β)
  let K₀ := g '' Icc (0 : ℝ) 1
  have hg : Continuous g := by fun_prop
  have hK₀ : IsCompact K₀ := isCompact_Icc.image hg
  let W : Set SpliceInput := (spliceOpen ∩ spliceFrame c f ⁻¹' ball 1 ε) ∩
    {p | 1 / 4 < spliceBlend p ⬝ᵥ spliceBlend p}
  have hW : IsOpen W :=
    ((contDiffOn_spliceFrame c f).continuousOn.isOpen_inter_preimage isOpen_spliceOpen
      isOpen_ball).inter (isOpen_lt continuous_const continuous_spliceBlend_dot)
  have hfc : f ⬝ᵥ c = 0 := by rw [dotProduct_comm]; exact hcf
  have hblend (β : ℝ) : spliceBlend (g β) = f := by
    have hmix : spliceMix (g β) = f := by
      simp only [spliceMix, g]
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [spliceBlend, hmix]
    simp [g, hfc]
  have hK₀W : K₀ ⊆ W := by
    rintro _ ⟨β, -, rfl⟩
    have hb := hblend β
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 1 / 8 < spliceBlend (g β) ⬝ᵥ spliceBlend (g β)
      rw [hb, hf]; norm_num
    · change spliceFrame c f (g β) ∈ ball 1 ε
      rw [spliceFrame, hb, unitNormalize_of_dotProduct_self hf]
      change frameMatrix c f * (frameMatrix c f)ᵀ ∈ ball 1 ε
      rw [frameMatrix_mul_transpose hc hf hcf]
      exact mem_ball_self hε
    · change 1 / 4 < spliceBlend (g β) ⬝ᵥ spliceBlend (g β)
      rw [hb, hf]; norm_num
  obtain ⟨δ, hδ, hsub⟩ := hK₀.exists_cthickening_subset_open hW hK₀W
  refine ⟨δ, hδ, fun p h1 h2 h3 h4 ↦ ?_⟩
  have hmem : p ∈ cthickening δ K₀ := by
    refine mem_cthickening_of_dist_le p (g p.2.2.2) δ K₀ ⟨p.2.2.2, h4, rfl⟩ ?_
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · rw [dist_eq_norm]; exact h1
    · rw [dist_eq_norm]; exact h2
    · rw [dist_eq_norm]; exact h3
    · exact (dist_self p.2.2.2).le.trans hδ.le
  obtain ⟨⟨-, hball⟩, hblendp⟩ := hsub hmem
  refine ⟨le_of_lt hblendp, ?_⟩
  have := mem_ball.1 hball
  rw [dist_eq_norm] at this
  exact this.le

end JainFirst.Unconditional.StageGluing.Frames.Transport
