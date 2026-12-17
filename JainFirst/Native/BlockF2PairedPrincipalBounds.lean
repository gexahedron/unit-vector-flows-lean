module

public import JainFirst.Native.BlockF2PairedPrincipalFrame
public import JainFirst.Native.BlockF2EndCornerPatch
import all JainFirst.Native.BlockF2EndCornerPatch
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Norm control of the two-edge paired frame and its inverse

The interpolated frame is close to the identity when the principal coefficient
is close to its limit. Its first derivative is controlled by the coefficient
and its first derivative. A quantitative inverse estimate then controls both
directions of the actual local change of fibre.
-/

public noncomputable section

open Module Set
open scoped ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {ι ι' V : Type} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Point" => (ℝ × ℝ)

private theorem norm_fderiv_second_le (z : Point) :
    ‖fderiv ℝ Prod.snd z‖ ≤ 1 := by
  rw [fderiv_snd]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.2‖ ≤ 1 * max ‖v.1‖ ‖v.2‖
  simpa only [one_mul] using le_max_right ‖v.1‖ ‖v.2‖

omit [FiniteDimensional ℝ V] in
private theorem norm_fderiv_weighted_variation_le
    (L : Endomorphism →L[ℝ] Endomorphism) (J₀ : Endomorphism) (J : Point → Endomorphism)
    {c : Point → ℝ} {z : Point} (hc : DifferentiableAt ℝ c z) (hJ : DifferentiableAt ℝ J z)
    (hcz : |c z| ≤ 1) (hcd : ‖fderiv ℝ c z‖ ≤ 1) :
    ‖fderiv ℝ (fun y ↦ c y • L (J y - J₀)) z‖ ≤
      ‖L‖ * (‖J z - J₀‖ + ‖fderiv ℝ J z‖) := by
  let A := fun y ↦ L (J y - J₀)
  have hA := L.hasFDerivAt.comp z (hJ.hasFDerivAt.sub_const J₀)
  have ha : DifferentiableAt ℝ A z := hA.differentiableAt
  have hd : fderiv ℝ A z = L.comp (fderiv ℝ J z) := hA.fderiv
  have ha' : ‖fderiv ℝ A z‖ ≤ ‖L‖ * ‖fderiv ℝ J z‖ := by
    rw [hd]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hA0 : ‖A z‖ ≤ ‖L‖ * ‖J z - J₀‖ := L.le_opNorm _
  calc
    _ ≤ |c z| * ‖fderiv ℝ A z‖ + ‖fderiv ℝ c z‖ * ‖A z‖ :=
      norm_fderiv_cutoff_mul_le c A hc ha
    _ ≤ ‖fderiv ℝ A z‖ + ‖A z‖ := add_le_add
      (mul_le_of_le_one_left (norm_nonneg (fderiv ℝ A z)) hcz)
      (mul_le_of_le_one_left (norm_nonneg (A z)) hcd)
    _ ≤ _ := by rw [mul_add, add_comm (‖L‖ * ‖J z - J₀‖)]; exact add_le_add ha' hA0

/-- The varying paired frame is close to the identity on the entire strip,
including each of the two boundary lines. -/
theorem norm_stripPairedPrincipalFrame_sub_id_le
    (b₀ : Basis (Sum ι ι) ℝ V) (b₁ : Basis (Sum ι' ι') ℝ V)
    (J₀ J : Endomorphism) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (h₀ : ∀ i, J₀ (b₀ (Sum.inl i)) = b₀ (Sum.inr i))
    (h₁ : ∀ i, J₀ (b₁ (Sum.inl i)) = b₁ (Sum.inr i)) :
    ‖stripPairedPrincipalFrame b₀ b₁ J r - ContinuousLinearMap.id ℝ V‖ ≤
      (‖stripPairedPrincipalVariation b₀‖ + ‖stripPairedPrincipalVariation b₁‖) * ‖J - J₀‖ := by
  let L₀ := stripPairedPrincipalVariation b₀
  let L₁ := stripPairedPrincipalVariation b₁
  rw [stripPairedPrincipalFrame_var b₀ b₁ J₀ J r h₀ h₁, add_sub_cancel_left, add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · change ‖(1 - r) • L₀ (J - J₀)‖ ≤ ‖L₀‖ * ‖J - J₀‖
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])).trans (L₀.le_opNorm _)
  · change ‖r • L₁ (J - J₀)‖ ≤ ‖L₁‖ * ‖J - J₀‖
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (L₁.le_opNorm _)

/-- The two paired bases control the size and first derivative of the true
interpolation by the coefficient's C¹ deviation in exactly the given norm. -/
theorem norm_stripPairedPrincipalFrame_jet_le
    (b₀ : Basis (Sum ι ι) ℝ V) (b₁ : Basis (Sum ι' ι') ℝ V)
    (J₀ : Endomorphism) (J : Point → Endomorphism) {z : Point}
    (hz : z.2 ∈ Icc (0 : ℝ) 1) (hJ : DifferentiableAt ℝ J z)
    (h₀ : ∀ i, J₀ (b₀ (Sum.inl i)) = b₀ (Sum.inr i))
    (h₁ : ∀ i, J₀ (b₁ (Sum.inl i)) = b₁ (Sum.inr i)) :
    let B := fun w : Point ↦ stripPairedPrincipalFrame b₀ b₁ (J w) w.2
    ‖B z - ContinuousLinearMap.id ℝ V‖ + ‖fderiv ℝ B z‖ ≤
      (2 * (‖stripPairedPrincipalVariation b₀‖ + ‖stripPairedPrincipalVariation b₁‖)) *
        (‖J z - J₀‖ + ‖fderiv ℝ J z‖) := by
  let B := fun w : Point ↦ stripPairedPrincipalFrame b₀ b₁ (J w) w.2
  let L₀ := stripPairedPrincipalVariation b₀
  let L₁ := stripPairedPrincipalVariation b₁
  let G₀ := fun w : Point ↦ (1 - w.2) • L₀ (J w - J₀)
  let G₁ := fun w : Point ↦ w.2 • L₁ (J w - J₀)
  have hB : B = fun w ↦ ContinuousLinearMap.id ℝ V + G₀ w + G₁ w := by
    funext w
    exact (stripPairedPrincipalFrame_var b₀ b₁ J₀ (J w) w.2 h₀ h₁).trans (add_assoc _ _ _).symm
  have hc₀ := differentiableAt_snd (𝕜 := ℝ) (p := z) |>.const_sub (1 : ℝ)
  have hc₁ := differentiableAt_snd (𝕜 := ℝ) (p := z)
  have hc₀a : |(1 : ℝ) - z.2| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]; linarith [hz.1]
  have hc₁a : |z.2| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hc₀d : ‖fderiv ℝ (fun y : Point ↦ 1 - y.2) z‖ ≤ 1 := by
    rw [fderiv_const_sub, norm_neg]
    exact norm_fderiv_second_le z
  have hc₁d := norm_fderiv_second_le z
  have hG₀ : DifferentiableAt ℝ G₀ z := hc₀.smul (L₀.differentiableAt.comp z (hJ.sub_const J₀))
  have hG₁ : DifferentiableAt ℝ G₁ z := hc₁.smul (L₁.differentiableAt.comp z (hJ.sub_const J₀))
  have hG₀d : ‖fderiv ℝ G₀ z‖ ≤ ‖L₀‖ * (‖J z - J₀‖ + ‖fderiv ℝ J z‖) :=
    norm_fderiv_weighted_variation_le L₀ J₀ J hc₀ hJ hc₀a hc₀d
  have hG₁d : ‖fderiv ℝ G₁ z‖ ≤ ‖L₁‖ * (‖J z - J₀‖ + ‖fderiv ℝ J z‖) :=
    norm_fderiv_weighted_variation_le L₁ J₀ J hc₁ hJ hc₁a hc₁d
  have hval : ‖B z - ContinuousLinearMap.id ℝ V‖ ≤ (‖L₀‖ + ‖L₁‖) * ‖J z - J₀‖ := by
    exact norm_stripPairedPrincipalFrame_sub_id_le b₀ b₁ J₀ (J z) hz h₀ h₁
  have hderiv : ‖fderiv ℝ B z‖ ≤ (‖L₀‖ + ‖L₁‖) * (‖J z - J₀‖ + ‖fderiv ℝ J z‖) := by
    have hd := ((hG₀.hasFDerivAt.const_add (ContinuousLinearMap.id ℝ V)).add hG₁.hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ ContinuousLinearMap.id ℝ V + G₀ w + G₁ w) z = _ at hd
    rw [hB, hd, add_mul]
    exact (norm_add_le (fderiv ℝ G₀ z) (fderiv ℝ G₁ z)).trans (add_le_add hG₀d hG₁d)
  change ‖B z - ContinuousLinearMap.id ℝ V‖ + ‖fderiv ℝ B z‖ ≤
    (2 * (‖L₀‖ + ‖L₁‖)) * (‖J z - J₀‖ + ‖fderiv ℝ J z‖)
  exact (add_le_add hval hderiv).trans (by
    nlinarith [mul_nonneg (add_nonneg (norm_nonneg L₀) (norm_nonneg L₁))
      (norm_nonneg (fderiv ℝ J z))])

omit [FiniteDimensional ℝ V] in
/-- Uniform inverse and value bounds for a frame within one half of the identity. -/
theorem stripFibreMap_isInvertible_and_bound_of_norm_sub_id_le_half [CompleteSpace V]
    (B : Endomorphism) (hB : ‖B - ContinuousLinearMap.id ℝ V‖ ≤ (1 / 2 : ℝ)) :
    B.IsInvertible ∧ ‖B‖ ≤ 2 ∧ ‖B.inverse‖ ≤ 2 := by
  let I := ContinuousLinearMap.id ℝ V
  have hI : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  have hnormI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnormInv : ‖I.inverse‖ ≤ 1 := by
    rw [show I.inverse = I from ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)]
    exact hnormI
  have hsmall : 1 * ‖B - I‖ < 1 := by rw [one_mul]; linarith
  refine ⟨hI.of_mul_norm_sub_lt hnormInv hsmall, ?_, ?_⟩
  · calc
      ‖B‖ = ‖(B - I) + I‖ := by rw [sub_add_cancel]
      _ ≤ ‖B - I‖ + ‖I‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  · refine (hI.norm_inverse_le_of_mul_norm_sub_lt hnormInv hsmall).trans ?_
    apply (div_le_iff₀ (sub_pos.mpr hsmall)).mpr
    rw [one_mul]
    linarith

omit [FiniteDimensional ℝ V] in
/-- The operator norm of the differentiated inverse has the expected
two factors of the inverse norm. -/
theorem norm_fderiv_stripFibreMap_inverse_le [CompleteSpace V]
    (B : Point → Endomorphism) {z : Point} (hd : DifferentiableAt ℝ B z)
    (hI : (B z).IsInvertible) :
    ‖fderiv ℝ (fun w ↦ (B w).inverse) z‖ ≤ ‖(B z).inverse‖ ^ 2 * ‖fderiv ℝ B z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [hd.fderiv_clm_inverse hI v, norm_neg]
  let I := (B z).inverse
  change ‖I.comp ((fderiv ℝ B z v).comp I)‖ ≤ (‖I‖ ^ 2 * ‖fderiv ℝ B z‖) * ‖v‖
  calc
    _ ≤ ‖I‖ * ‖(fderiv ℝ B z v).comp I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖I‖ * (‖fderiv ℝ B z v‖ * ‖I‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖I‖ * ((‖fderiv ℝ B z‖ * ‖v‖) * ‖I‖) := by gcongr; exact (fderiv ℝ B z).le_opNorm v
    _ = _ := by ring

end JainFirst.Native.Slice.Block
