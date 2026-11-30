module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Smooth parameter dependence for the actual inverse of a small perturbation. -/

open Function Set Filter
open scoped ContDiff NNReal Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- The whole-plane inverse for an identity plus a uniformly small correction. -/
def smallCorrectionHomeomorph (q : ℂ → ℂ) (hq : LipschitzWith (1 / 2 : ℝ≥0) q) : ℂ ≃ₜ ℂ := by
  let I := ContinuousLinearEquiv.refl ℝ ℂ
  have hA : ApproximatesLinearOn (fun w ↦ w + q w) (I : ℂ →L[ℝ] ℂ) univ (1 / 2) := by
    intro a _ b _
    change ‖a + q a - (b + q b) - (a - b)‖ ≤ _
    rw [show a + q a - (b + q b) - (a - b) = q a - q b by abel]
    exact hq.norm_sub_le a b
  have hI : ‖(I.symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := ContinuousLinearMap.nnNorm_id
  exact ApproximatesLinearOn.toHomeomorph _ (f' := I) hA
    (Or.inr (by rw [hI,inv_one]; norm_num))

theorem smallCorrectionHomeomorph_apply (q : ℂ → ℂ)
    (hq : LipschitzWith (1 / 2 : ℝ≥0) q) (w : ℂ) :
    smallCorrectionHomeomorph q hq w = w + q w := by
  unfold smallCorrectionHomeomorph ApproximatesLinearOn.toHomeomorph
  rw [OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_apply]
  simp only [ApproximatesLinearOn.toOpenPartialHomeomorph_coe]

section Parameters

variable {P : Type*}

/-- The inverse in each complex fibre. Its arbitrary values away from the
smallness region play no role in the smoothness theorem. -/
def smallCorrectionInverse (Q : P × ℂ → ℂ) (x : P × ℂ) : ℂ := by
  classical
  exact if hx : LipschitzWith (1 / 2 : ℝ≥0) (fun w ↦ Q (x.1,w)) then
    (smallCorrectionHomeomorph _ hx).symm x.2 else x.2

theorem smallCorrectionInverse_eq (Q : P × ℂ → ℂ) {p : P}
    (hp : LipschitzWith (1 / 2 : ℝ≥0) (fun w ↦ Q (p,w))) (y : ℂ) :
    smallCorrectionInverse Q (p,y) = (smallCorrectionHomeomorph _ hp).symm y := by
  classical
  unfold smallCorrectionInverse
  exact dite_eq_left hp

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem smallCorrection_totalDerivative_bijective
    (G : P × ℂ →L[ℝ] ℂ)
    (hL : ‖G.comp (ContinuousLinearMap.inr ℝ P ℂ)‖ ≤ (1 / 2 : ℝ)) :
    Bijective ((ContinuousLinearMap.fst ℝ P ℂ).prod (ContinuousLinearMap.snd ℝ P ℂ + G)) := by
  let L := G.comp (ContinuousLinearMap.inr ℝ P ℂ)
  have hLip : LipschitzWith (1 / 2 : ℝ≥0) L := by
    apply lipschitzWith_iff_norm_sub_le.2
    intro x y
    rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  let f : ℂ ≃ₜ ℂ := smallCorrectionHomeomorph L hLip
  let D := (ContinuousLinearMap.fst ℝ P ℂ).prod (ContinuousLinearMap.snd ℝ P ℂ + G)
  have hD (a : P) (b : ℂ) : D (a,b) = (a, f b + G (a,0)) := by
    change (a, b + G (a,b)) = _
    rw [smallCorrectionHomeomorph_apply]
    have hab : (a,b) = (a,0) + (0,b) := by simp
    change (a, b + G (a,b)) = (a, (b + G (0,b)) + G (a,0))
    rw [hab, map_add]
    congr 1
    abel
  change Bijective D
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ he
    rw [hD,hD] at he
    have ha : a = a' := congrArg Prod.fst he
    subst a'
    have hb : f b + G (a,0) = f b' + G (a,0) := congrArg Prod.snd he
    exact Prod.ext rfl (f.injective (add_right_cancel hb))
  · rintro ⟨a,b⟩
    refine ⟨(a, f.symm (b - G (a,0))), ?_⟩
    rw [hD, f.apply_symm_apply, sub_add_cancel]

/-- The inverse is jointly smooth on every open set of parameters for which
all the fibre corrections satisfy the strict contraction bound. -/
theorem smallCorrectionInverse_contDiffAt [CompleteSpace P] (Q : P × ℂ → ℂ)
    (hQ : ContDiff ℝ ∞ Q) {U : Set P} (hU : IsOpen U)
    (hLip : ∀ p ∈ U, LipschitzWith (1 / 2 : ℝ≥0) (fun w ↦ Q (p,w)))
    {p : P} (hp : p ∈ U) (y : ℂ) : ContDiffAt ℝ ∞ (smallCorrectionInverse Q) (p,y) := by
  let F : P × ℂ → P × ℂ := fun x ↦ (x.1, x.2 + Q x)
  let w := smallCorrectionInverse Q (p,y)
  have hFw : F (p,w) = (p,y) := by
    change (p, w + Q (p,w)) = (p,y)
    congr 1
    let f := smallCorrectionHomeomorph _ (hLip p hp)
    have hw : w = f.symm y := smallCorrectionInverse_eq Q (hLip p hp) y
    rw [← smallCorrectionHomeomorph_apply _ (hLip p hp)]
    change f w = y
    rw [hw, f.apply_symm_apply]
  let G := fderiv ℝ Q (p,w)
  have hG : HasFDerivAt Q G (p,w) := (hQ.differentiable (by simp) _).hasFDerivAt
  have hL : HasFDerivAt (fun z ↦ Q (p,z)) (G.comp (ContinuousLinearMap.inr ℝ P ℂ)) w :=
    hG.comp w (hasFDerivAt_prodMk_right p w)
  have hNorm : ‖G.comp (ContinuousLinearMap.inr ℝ P ℂ)‖ ≤ (1 / 2 : ℝ) := by
    rw [← hL.fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hLip p hp)
  let D := (ContinuousLinearMap.fst ℝ P ℂ).prod (ContinuousLinearMap.snd ℝ P ℂ + G)
  have hD : Bijective D := smallCorrection_totalDerivative_bijective G hNorm
  let L : (P × ℂ) ≃L[ℝ] (P × ℂ) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hF : ContDiffAt ℝ ∞ F (p,w) :=
    (contDiff_fst.prodMk (contDiff_snd.add hQ)).contDiffAt
  have hDF : HasFDerivAt F (L : (P × ℂ) →L[ℝ] (P × ℂ)) (p,w) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hG)
  have hInfinity : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hF.toOpenPartialHomeomorph F hDF hInfinity
  have he_t : (p,y) ∈ e.target := hFw ▸ hF.image_mem_toOpenPartialHomeomorph_target hDF hInfinity
  have he_sm : ContDiffAt ℝ ∞ (fun x ↦ (e.symm x).2) (p,y) := by
    have he := hF.to_localInverse hDF hInfinity
    rw [hFw] at he
    exact contDiffAt_snd.comp _ he
  apply he_sm.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds he_t,
    continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with x hx hpx
  have hEq : F (e.symm x) = x := e.right_inv hx
  have hFirst : (e.symm x).1 = x.1 := by
    have h := congrArg (fun u : P × ℂ ↦ u.1) hEq
    exact h
  have hSecond : (e.symm x).2 + Q (x.1,(e.symm x).2) = x.2 := by
    simpa only [F, ← hFirst] using congrArg Prod.snd hEq
  let f := smallCorrectionHomeomorph _ (hLip x.1 hpx)
  have h' : f ((e.symm x).2) = x.2 := by
    rw [smallCorrectionHomeomorph_apply]
    exact hSecond
  have hx' : smallCorrectionInverse Q x = f.symm x.2 :=
    smallCorrectionInverse_eq Q (hLip x.1 hpx) x.2
  rw [hx', ← h', f.symm_apply_apply]

end Parameters
end JainFirst.NativeInterface.V2
