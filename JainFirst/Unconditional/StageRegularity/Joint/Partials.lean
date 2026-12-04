module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The full derivative of a joint section from its two partial derivatives

The step of `exists_roundGraphRelativeJointCenters` that reads the full derivative of the joint
section at the centre from the state derivative of the reference slice and the parameter
derivative at the zero state (template `RoundGraphRelativeJointCenterExistence.lean`), stated for
any smooth map `C : Q × Λ → Y` on `R ×ˢ univ` with `R` open. For the joint section of
`JointSectionExists` (`b₀ = 0`, `L = S.spatialLinearization …`, `dP = dParam`) it gives
`fderiv ℝ C (0, p₀) = L.coprod dParam` and the left partial `L`.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Unconditional.StageRegularity

set_option autoImplicit false

/-- A map smooth on `R ×ˢ univ` (`R` open) whose two partial maps through `(b₀, p₀)` have the
derivatives `L` and `dP` has full derivative `L.coprod dP` there; its compositions with `inl` and
`inr` are `L` and `dP`. -/
theorem fderiv_eq_coprod_of_partials {Q Λ Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : Q × Λ → Y) {R : Set Q} (hR : IsOpen R) {b₀ : Q} (hb₀ : b₀ ∈ R) (p₀ : Λ)
    (hC : ContDiffOn ℝ ∞ C (R ×ˢ univ)) {L : Q →L[ℝ] Y}
    (hL : HasFDerivAt (fun b ↦ C (b, p₀)) L b₀) {dP : Λ →L[ℝ] Y}
    (hP : HasFDerivAt (fun p ↦ C (b₀, p)) dP p₀) :
    HasFDerivAt C (L.coprod dP) (b₀, p₀) ∧
      (fderiv ℝ C (b₀, p₀)).comp (ContinuousLinearMap.inl ℝ Q Λ) = L ∧
      (fderiv ℝ C (b₀, p₀)).comp (ContinuousLinearMap.inr ℝ Q Λ) = dP := by
  have hAt : ContDiffAt ℝ ∞ C (b₀, p₀) :=
    hC.contDiffAt ((hR.prod isOpen_univ).mem_nhds ⟨hb₀, mem_univ p₀⟩)
  have hDiff : DifferentiableAt ℝ C (b₀, p₀) := hAt.differentiableAt (by simp)
  have hInl : HasFDerivAt (fun x : Q ↦ (x, p₀)) (ContinuousLinearMap.inl ℝ Q Λ) b₀ :=
    hasFDerivAt_prodMk_left b₀ p₀
  have hInr : HasFDerivAt (fun p : Λ ↦ (b₀, p)) (ContinuousLinearMap.inr ℝ Q Λ) p₀ :=
    hasFDerivAt_prodMk_right b₀ p₀
  have hleft : (fderiv ℝ C (b₀, p₀)).comp (ContinuousLinearMap.inl ℝ Q Λ) = L :=
    (hDiff.hasFDerivAt.comp b₀ hInl).unique hL
  have hright : (fderiv ℝ C (b₀, p₀)).comp (ContinuousLinearMap.inr ℝ Q Λ) = dP :=
    (hDiff.hasFDerivAt.comp p₀ hInr).unique hP
  have hCo : ((fderiv ℝ C (b₀, p₀)).comp (ContinuousLinearMap.inl ℝ Q Λ)).coprod
      ((fderiv ℝ C (b₀, p₀)).comp (ContinuousLinearMap.inr ℝ Q Λ)) = fderiv ℝ C (b₀, p₀) :=
    ContinuousLinearMap.coprod_comp_inl_inr _
  rw [hleft, hright] at hCo
  exact ⟨hCo ▸ hDiff.hasFDerivAt, hleft, hright⟩

end JainFirst.Unconditional.StageRegularity
