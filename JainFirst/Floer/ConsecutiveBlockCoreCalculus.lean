module

public import JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.UnaryStripPerturbations

/-! Smoothness and affine covariance of the actual interior source cutoffs. -/

public noncomputable section

open Complex Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2

open Floer

variable {n : ℕ}

private theorem mark_contDiff (i : Fin n) : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ q.1 i) :=
  (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst

theorem blockCoreCoordinate_contDiffAt (B : ConsecutiveMarkBlock n) {p : (Fin n → ℝ) × ℂ}
    (hx : StrictMono p.1) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ blockCoreCoordinate q.1 B q.2) p := by
  by_cases hB : B.first = B.last
  · have h : (fun q : (Fin n → ℝ) × ℂ ↦ blockCoreCoordinate q.1 B q.2) = fun _ ↦ 0 := by
      funext q
      simp [blockCoreCoordinate,ConsecutiveMarkBlock.width,hB]
    rw [h]
    exact contDiffAt_const
  have h₁ : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ q.2 - (q.1 B.first : ℂ)) :=
    contDiff_snd.sub (ofRealCLM.contDiff.comp (mark_contDiff B.first))
  have h₂ : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ (B.width q.1 : ℂ)) :=
    ofRealCLM.contDiff.comp ((mark_contDiff B.last).sub (mark_contDiff B.first))
  exact UnaryStrip.contDiffAt_complex_div h₁.contDiffAt h₂.contDiffAt
    (ofReal_ne_zero.mpr (sub_ne_zero.mpr (hx.injective.ne (Ne.symm hB))))

theorem blockExteriorWeight_contDiffAt (B : ConsecutiveMarkBlock n) {p : (Fin n → ℝ) × ℂ}
    (hx : StrictMono p.1) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ blockExteriorWeight q.1 B q.2) p := by
  have hSq : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ B.radiusSq q.1 q.2) :=
    ProjectiveBlock.contDiff_normSq.comp (contDiff_snd.sub (ofRealCLM.contDiff.comp (mark_contDiff B.first)))
  have hN (j : Option (Fin n)) (hj : ∀ i, j = some i → i ≠ B.first) :
      ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ neighborFactor q.1 B q.2 j) p := by
    cases j with
    | none => exact contDiffAt_const
    | some i =>
      have hg : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ (q.1 i - q.1 B.first)^2) :=
        ((mark_contDiff i).sub (mark_contDiff B.first)).pow 2
      have h₀ : (p.1 i - p.1 B.first)^2 ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr (hx.injective.ne (hj i rfl)))
      exact (cutOff_contDiff _ _).contDiffAt.comp p (hSq.contDiffAt.div hg.contDiffAt h₀)
  exact (hN _ (fun _ h ↦ B.neighbor_ne_first (Or.inl h))).mul
    (hN _ (fun _ h ↦ B.neighbor_ne_first (Or.inr h)))

theorem blockFreeWeight_contDiffAt {p : (Fin n → ℝ) × ℂ}
    (hx : StrictMono p.1) (hw : ∀ i, p.2 ≠ (p.1 i : ℂ)) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ blockFreeWeight q.1 q.2) p := by
  unfold blockFreeWeight
  apply contDiffAt_prod
  intro B _
  exact contDiffAt_const.sub (blockMask_contDiffAt B hx (hw B.first))

theorem blockCoreCoordinate_affine (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ)
    {a : ℝ} (ha : 0 < a) (c : ℝ) :
    blockCoreCoordinate (fun i ↦ a*x i+c) B ((a : ℂ)*w+(c : ℂ)) = blockCoreCoordinate x B w := by
  have hW : B.width (fun i ↦ a*x i+c) = a*B.width x := by unfold ConsecutiveMarkBlock.width; ring
  have hSub : (a : ℂ)*w+(c : ℂ) - ((a*x B.first+c : ℝ) : ℂ) = (a : ℂ)*(w-(x B.first : ℂ)) := by
    push_cast
    ring
  unfold blockCoreCoordinate
  rw [hSub,hW,ofReal_mul,mul_div_mul_left _ _ (ofReal_ne_zero.mpr ha.ne')]

theorem blockExteriorWeight_affine (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ)
    {a : ℝ} (ha : 0 < a) (c : ℝ) :
    blockExteriorWeight (fun i ↦ a*x i+c) B ((a : ℂ)*w+(c : ℂ)) = blockExteriorWeight x B w := by
  let y (i : Fin n) := a*x i+c
  let z := (a : ℂ)*w+(c : ℂ)
  have hΔ (j : Fin n) : y j - y B.first = a * (x j - x B.first) := by unfold y; ring
  have hR : B.radiusSq y z = a^2 * B.radiusSq x w := by
    rw [B.radiusSq_eq,B.radiusSq_eq]
    have h : z - (y B.first : ℂ) = (a : ℂ) * (w - (x B.first : ℂ)) := by
      unfold z y
      push_cast
      ring
    unfold ConsecutiveMarkBlock.radius
    rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
  have hN (j : Option (Fin n)) : neighborFactor y B z j = neighborFactor x B w j := by
    cases j with
    | none => rfl
    | some i =>
      unfold neighborFactor
      dsimp only [Option.elim]
      rw [hR,hΔ,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
  change blockExteriorWeight y B z = blockExteriorWeight x B w
  simp only [blockExteriorWeight,hN]

theorem blockFreeWeight_affine (x : Fin n → ℝ) (w : ℂ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    blockFreeWeight (fun i ↦ a*x i+c) ((a : ℂ)*w+(c : ℂ)) = blockFreeWeight x w := by
  simp only [blockFreeWeight,blockMask_affine x _ w ha c]

theorem blockCoreBump_eq_zero_of_im_zero {w : ℂ} (hw : w.im = 0) : blockCoreBump w = 0 := by
  by_contra h
  have hN := blockCoreBump_support h
  have hI := Complex.abs_im_le_norm (w - Complex.I)
  rw [sub_im,I_im,hw,zero_sub,abs_neg,abs_one] at hI
  linarith

end JainFirst.NativeInterface.V2
