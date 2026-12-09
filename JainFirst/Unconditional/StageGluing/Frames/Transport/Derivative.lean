module

public import JainFirst.Unconditional.StageGluing.Frames.Transport.Window

/-!
# The first derivative of the spliced matrix

For every well-defined neck the strip derivative of the spliced matrix is bounded by one constant
(depending only on the fixed data) times the derivative of the neck strip plus the derivatives of the
two translated fixed transports plus one. The constant comes from the splice function on a compact
set (`exists_spliceFrame_fderiv_bound`), the cutoff, and `‖Π‖ ≤ 3`.
-/

@[expose] public noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Q" => ChordInterval × ChordInterval
local notation "S₀" => Floer.closedStrip

theorem uniqueDiffOn_closedStrip' : UniqueDiffOn ℝ Floer.closedStrip := by
  have heq : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

/-- Translation in the strip direction preserves derivatives within the closed strip. -/
theorem hasFDerivWithinAt_translate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ × ℝ → X} (a : ℝ) {z : ℝ × ℝ}
    (hF : DifferentiableWithinAt ℝ F S₀ (z.1 + a, z.2)) :
    HasFDerivWithinAt (fun w : ℝ × ℝ ↦ F (w.1 + a, w.2))
      (fderivWithin ℝ F S₀ (z.1 + a, z.2)) S₀ z := by
  have hτ : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 + a, w.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) z).add_const ((a, 0) : ℝ × ℝ)
    have he : (fun w : ℝ × ℝ ↦ id w + (a, 0)) = fun w ↦ (w.1 + a, w.2) := by
      funext w; ext <;> simp
    rwa [he] at h
  have h := hF.hasFDerivWithinAt.comp z hτ.hasFDerivWithinAt
    (show MapsTo (fun w : ℝ × ℝ ↦ (w.1 + a, w.2)) S₀ S₀ from fun w hw ↦ hw)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- Right multiplication by a fixed matrix. -/
def mulRightCLM (A : M₃) : M₃ →L[ℝ] M₃ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M * A
      map_add' := fun M N ↦ Matrix.add_mul M N A
      map_smul' := fun a M ↦ Matrix.smul_mul a M A }

theorem norm_mulRightCLM_le (A : M₃) : ‖mulRightCLM A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun M ↦ by
    rw [mul_comm ‖A‖]
    exact norm_mul_le M A

variable {uu vv : C(Q, UnitSphere)} {Tu : SphereStripTransport uu} {Tv : SphereStripTransport vv}
  {c : UnitSphere} {f : R³}

theorem norm_input_le (hF : SpliceFixed Tu Tv c f) (S : SpliceData uu vv) (q : Q) :
    ‖S.input Tu Tv f q‖ ≤ 1 := by
  have hl : ((endLeft Tu)ᵀ *ᵥ f) ⬝ᵥ ((endLeft Tu)ᵀ *ᵥ f) = 1 := by
    rw [mulVec_dotProduct_mulVec_of_mem (transpose_mem_of_mem (endLeft_mem Tu)), hF.f_unit]
  have hr : ((endRight Tv)ᵀ *ᵥ f) ⬝ᵥ ((endRight Tv)ᵀ *ᵥ f) = 1 := by
    rw [mulVec_dotProduct_mulVec_of_mem (transpose_mem_of_mem (endRight_mem Tv)), hF.f_unit]
  have h2 : ‖Tu.matrix (JainFirst.Native.BlockG2.lengthShift S.R q.1, q.2) *ᵥ
      ((endLeft Tu)ᵀ *ᵥ f)‖ ≤ 1 := norm_le_one_of_dotProduct_self_le
    (by rw [mulVec_dotProduct_mulVec_of_mem (Tu.orthogonal _), hl])
  have h3 : ‖Tv.matrix (JainFirst.Native.BlockG2.lengthShift (-S.R) q.1, q.2) *ᵥ
      ((endRight Tv)ᵀ *ᵥ f)‖ ≤ 1 := norm_le_one_of_dotProduct_self_le
    (by rw [mulVec_dotProduct_mulVec_of_mem (Tv.orthogonal _), hr])
  have h4 : ‖spliceCutoff q.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(spliceCutoff_mem q.1).1], (spliceCutoff_mem q.1).2⟩
  exact norm_prod_le_iff.2 ⟨norm_rawPt_le_one _, norm_prod_le_iff.2 ⟨h2,
    norm_prod_le_iff.2 ⟨h3, h4⟩⟩⟩

/-- **Uniform derivative bound of the spliced matrix.** -/
theorem exists_matrixFun_fderiv_bound (hF : SpliceFixed Tu Tv c f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SpliceData uu vv, S.Good Tu Tv c f → ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w : ℝ × ℝ ↦
          S.matrixFun Tu Tv c f (stripParameter w.1, chordParameter w.2)) S₀ z‖ ≤
        C * (‖fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z‖ +
          ‖fderivWithin ℝ (stripMap Tu.matrix) S₀ (z.1 + S.R, z.2)‖ +
          ‖fderivWithin ℝ (stripMap Tv.matrix) S₀ (z.1 + -S.R, z.2)‖ + 1) := by
  obtain ⟨Cs, hCs⟩ := exists_spliceFrame_fderiv_bound (rawPt c) f
  obtain ⟨Cβ, hCβ0, hCβ⟩ := exists_spliceCutoff_fderiv_bound
  let C' := max Cs 0
  refine ⟨3 * C' * max 1 Cβ, by positivity, fun S hG z hz ↦ ?_⟩
  let lv := (endLeft Tu)ᵀ *ᵥ f
  let rv := (endRight Tv)ᵀ *ᵥ f
  have hlv : ‖lv‖ ≤ 1 := norm_le_one_of_dotProduct_self_le (by
    rw [mulVec_dotProduct_mulVec_of_mem (transpose_mem_of_mem (endLeft_mem Tu)), hF.f_unit])
  have hrv : ‖rv‖ ≤ 1 := norm_le_one_of_dotProduct_self_le (by
    rw [mulVec_dotProduct_mulVec_of_mem (transpose_mem_of_mem (endRight_mem Tv)), hF.f_unit])
  -- the derivative of the input map
  have hd1 : DifferentiableWithinAt ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z :=
    (S.smooth.differentiableOn (by simp)) z hz
  have hdTu : DifferentiableWithinAt ℝ (stripMap Tu.matrix) S₀ (z.1 + S.R, z.2) :=
    (Tu.smooth.differentiableOn (by simp)) _ hz
  have hdTv : DifferentiableWithinAt ℝ (stripMap Tv.matrix) S₀ (z.1 + -S.R, z.2) :=
    (Tv.smooth.differentiableOn (by simp)) _ hz
  have hβ : HasFDerivAt (fun w : ℝ × ℝ ↦ spliceCutoff (stripParameter w.1))
      (fderiv ℝ (fun w : ℝ × ℝ ↦ spliceCutoff (stripParameter w.1)) z) z :=
    ((contDiff_spliceCutoff_strip.comp contDiff_fst).differentiable (by simp) z).hasFDerivAt
  let d2 := (mulVecCLM lv).comp (fderivWithin ℝ (stripMap Tu.matrix) S₀ (z.1 + S.R, z.2))
  let d3 := (mulVecCLM rv).comp (fderivWithin ℝ (stripMap Tv.matrix) S₀ (z.1 + -S.R, z.2))
  let d4 := fderiv ℝ (fun w : ℝ × ℝ ↦ spliceCutoff (stripParameter w.1)) z
  let Lg := (fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z).prod (d2.prod (d3.prod d4))
  have hg : HasFDerivWithinAt (S.inputStrip Tu Tv f) Lg S₀ z := by
    have h2 := (mulVecCLM lv).hasFDerivAt.comp_hasFDerivWithinAt z
      (hasFDerivWithinAt_translate S.R hdTu)
    have h3 := (mulVecCLM rv).hasFDerivAt.comp_hasFDerivWithinAt z
      (hasFDerivWithinAt_translate (-S.R) hdTv)
    have hsub : (fun w : ℝ × ℝ ↦ stripMap Tv.matrix (w.1 - S.R, w.2)) =
        fun w ↦ stripMap Tv.matrix (w.1 + -S.R, w.2) := by
      funext w; rw [sub_eq_add_neg]
    have h := hd1.hasFDerivWithinAt.prodMk (h2.prodMk (h3.prodMk hβ.hasFDerivWithinAt))
    convert h using 1
    funext w
    simp only [SpliceData.inputStrip, Function.comp_apply, mulVecCLM_apply, sub_eq_add_neg]
    rfl
  have hLg : ‖Lg‖ ≤ max 1 Cβ * (‖fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z‖ +
      ‖fderivWithin ℝ (stripMap Tu.matrix) S₀ (z.1 + S.R, z.2)‖ +
      ‖fderivWithin ℝ (stripMap Tv.matrix) S₀ (z.1 + -S.R, z.2)‖ + 1) := by
    have e2 : ‖d2‖ ≤ ‖fderivWithin ℝ (stripMap Tu.matrix) S₀ (z.1 + S.R, z.2)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((norm_mulVecCLM_le lv).trans hlv))
    have e3 : ‖d3‖ ≤ ‖fderivWithin ℝ (stripMap Tv.matrix) S₀ (z.1 + -S.R, z.2)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((norm_mulVecCLM_le rv).trans hrv))
    have e4 : ‖d4‖ ≤ Cβ := hCβ z
    have hprod : ‖Lg‖ ≤ ‖fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z‖ + ‖d2‖ + ‖d3‖ +
        ‖d4‖ := by
      simp only [Lg, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      have := norm_nonneg (fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z)
      have := norm_nonneg d2
      have := norm_nonneg d3
      have := norm_nonneg d4
      refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
    have hm : (1 : ℝ) ≤ max 1 Cβ := le_max_left _ _
    have hmβ : Cβ ≤ max 1 Cβ := le_max_right _ _
    have := norm_nonneg (fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z)
    have := norm_nonneg (fderivWithin ℝ (stripMap Tu.matrix) S₀ (z.1 + S.R, z.2))
    have := norm_nonneg (fderivWithin ℝ (stripMap Tv.matrix) S₀ (z.1 + -S.R, z.2))
    nlinarith
  -- the outer map
  have hmem : S.inputStrip Tu Tv f z ∈ spliceOpen := by
    rw [← S.input_strip]; exact SpliceData.input_mem_spliceOpen hG _
  have hΦ : HasFDerivAt (fun p ↦ mulRightCLM (S.align c) (spliceFrame (rawPt c) f p))
      ((mulRightCLM (S.align c)).comp (fderiv ℝ (spliceFrame (rawPt c) f)
        (S.inputStrip Tu Tv f z))) (S.inputStrip Tu Tv f z) :=
    (mulRightCLM (S.align c)).hasFDerivAt.comp _
      (differentiableAt_spliceFrame (rawPt c) f hmem).hasFDerivAt
  have hcomp := hΦ.comp_hasFDerivWithinAt z hg
  have heq : (fun w : ℝ × ℝ ↦ S.matrixFun Tu Tv c f (stripParameter w.1, chordParameter w.2)) =
      (fun p ↦ mulRightCLM (S.align c) (spliceFrame (rawPt c) f p)) ∘ S.inputStrip Tu Tv f := by
    funext w
    simp only [Function.comp_apply, SpliceData.matrixFun, SpliceData.input_strip]
    rfl
  rw [heq, hcomp.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  have hA : ‖mulRightCLM (S.align c)‖ ≤ 3 := (norm_mulRightCLM_le _).trans
    (norm_le_three_of_mem (spherePairRotationMatrix_mem_specialOrthogonal
      (rawPt_dotProduct_self _) hG.2))
  have hDF : ‖fderiv ℝ (spliceFrame (rawPt c) f) (S.inputStrip Tu Tv f z)‖ ≤ C' := by
    refine (hCs _ ?_ ?_).trans (le_max_left _ _)
    · rw [← S.input_strip]; exact norm_input_le hF S _
    · rw [← S.input_strip]; exact hG.1 _
  calc ‖((mulRightCLM (S.align c)).comp (fderiv ℝ (spliceFrame (rawPt c) f)
        (S.inputStrip Tu Tv f z))).comp Lg‖
      ≤ ‖mulRightCLM (S.align c)‖ * ‖fderiv ℝ (spliceFrame (rawPt c) f)
        (S.inputStrip Tu Tv f z)‖ * ‖Lg‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 3 * C' * (max 1 Cβ * (‖fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z‖ +
          ‖fderivWithin ℝ (stripMap Tu.matrix) S₀ (z.1 + S.R, z.2)‖ +
          ‖fderivWithin ℝ (stripMap Tv.matrix) S₀ (z.1 + -S.R, z.2)‖ + 1)) := by
        gcongr
    _ = _ := by ring

end JainFirst.Unconditional.StageGluing.Frames.Transport
