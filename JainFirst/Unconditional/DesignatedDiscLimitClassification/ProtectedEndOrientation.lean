module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryPresentation
public import JainFirst.Unconditional.NativeStripConvergence.Centres
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts

/-! Four protected test points in the actual unary source suffice to rule
out swapped exterior ends. An original finite set of bubble flags is
avoided by a fixed native source translation, not deleted. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.UnaryStrip JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem protected_samples_no_swapped_input
    {dseq : ℕ → PolygonDomain 1} {d : PolygonDomain 1} {r : ℕ → SphereAutomorphism}
    (h₀ : ∀ᶠ n in atTop, ((r n (unaryFullStripChart d (0,0) : OnePoint ℂ)).elim 0 id) ∈
      (dseq n).side 1)
    (h₁ : ∀ᶠ n in atTop, ((r n (unaryFullStripChart d (0,1) : OnePoint ℂ)).elim 0 id) ∈
      (dseq n).side 0)
    (h₂ : ∀ᶠ n in atTop, ((r n (unaryFullStripChart d (1,1) : OnePoint ℂ)).elim 0 id) ∈
      (dseq n).side 0)
    (hDomain : ∀ᶠ n in atTop, r n (unaryFullStripChart d (0,1/2) : OnePoint ℂ) ∈
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' (dseq n).surface) :
    ¬ Tendsto (fun n ↦ (r n).symm ((dseq n).puncture 1 : OnePoint ℂ)) atTop
      (𝓝 (d.puncture 0 : OnePoint ℂ)) := by
  intro hSwap
  let h n := levelMatrix (dseq n) d (r n)
  have hRead (j : Fin 2) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip)
      (hs : ∀ᶠ n in atTop, ((r n (unaryFullStripChart d p : OnePoint ℂ)).elim 0 id) ∈
        (dseq n).side j) : ∀ᶠ n in atTop, ∃ x : ℝ,
      h n • ((stripExp p.1 p.2 : ℂ) : OnePoint ℂ) = ((x:ℂ):OnePoint ℂ) ∧
        (j = 0 → 0 < x) ∧ (j = 1 → x < 0) := by
    filter_upwards [hs] with n hn
    let ζ := (r n (unaryFullStripChart d p : OnePoint ℂ)).elim 0 id
    have hfin : r n (unaryFullStripChart d p : OnePoint ℂ) = (ζ : OnePoint ℂ) := by
      cases hr : r n (unaryFullStripChart d p : OnePoint ℂ) with
      | infty =>
        exfalso
        have h0 : ζ = 0 := by simp only [ζ,hr]; rfl
        exact side_ne_zero _ j hn h0
      | coe z => simp only [ζ,hr]; rfl
    obtain ⟨x,hx,hx0,hx1⟩ := side_upper (dseq n) j hn
    refine ⟨x,?_ ,hx0,hx1⟩
    dsimp only [h]
    rw [levelMatrix_smul,upperGL_smul_stripExp _ hp,hfin,hx]
  have hHalf : ((0:ℝ),(1/2:ℝ)) ∈ Floer.closedStrip := by
    change (1/2:ℝ) ∈ Icc (0:ℝ) 1
    constructor <;> norm_num
  have hInterior : ∀ᶠ n in atTop, ∃ ζ : ℂ,
      h n • ((Complex.I:ℂ):OnePoint ℂ) = (ζ:OnePoint ℂ) ∧ 0 ≤ ζ.im := by
    filter_upwards [hDomain] with n hn
    obtain ⟨z,hz,hze⟩ := hn
    have hVal : h n • ((Complex.I:ℂ):OnePoint ℂ) =
        (upperGL (dseq n))⁻¹ • (z:OnePoint ℂ) := by
      dsimp only [h]
      rw [levelMatrix_smul,← stripExp_zero_half,upperGL_smul_stripExp _ hHalf,← hze]
    have hFin : ∃ ζ : ℂ, (upperGL (dseq n))⁻¹ • (z:OnePoint ℂ) = (ζ:OnePoint ℂ) := by
      cases hc : (upperGL (dseq n))⁻¹ • (z:OnePoint ℂ) with
      | infty =>
        exfalso
        rw [inv_smul_eq_iff,upperGL_smul_infty] at hc
        exact hz.2 ⟨0,(OnePoint.coe_injective hc).symm⟩
      | coe ζ => exact ⟨ζ,rfl⟩
    obtain ⟨ζ,hζ⟩ := hFin
    refine ⟨ζ,hVal.trans hζ,upperGL_im_nonneg (dseq n) ?_⟩
    rw [← hζ,smul_inv_smul]
    exact ⟨z,hz,rfl⟩
  have hFar := eventually_norm_gt_of_tendsto_infty (tendsto_levelMatrix_inv_zero_infty hSwap) 1
  have hp₁ : ((0:ℝ),(1:ℝ)) ∈ Floer.closedStrip := ⟨zero_le_one,le_rfl⟩
  have hp₂ : ((0:ℝ),(0:ℝ)) ∈ Floer.closedStrip := ⟨le_rfl,zero_le_one⟩
  have hp₃ : ((1:ℝ),(1:ℝ)) ∈ Floer.closedStrip := ⟨zero_le_one,le_rfl⟩
  have hP₁ := hRead 0 (0,1) hp₁ h₁
  have hP₂ := hRead 1 (0,0) hp₂ h₀
  have hP₃ := hRead 0 (1,1) hp₃ h₂
  obtain ⟨n,hn₁,hn₂,hn₃,hnI,hnFar⟩ := (hP₁.and (hP₂.and (hP₃.and (hInterior.and hFar)))).exists
  obtain ⟨y₁,hy₁,hP,_⟩ := hn₁
  obtain ⟨y₂,hy₂,_,hN⟩ := hn₂
  obtain ⟨y₃,hy₃,_,_⟩ := hn₃
  obtain ⟨ζ,hζ,hζI⟩ := hnI
  have hExp : Real.exp (-Real.pi*1) < 1 := by
    have hh := Real.exp_lt_exp.2 (show -Real.pi*1 < 0 by linarith [Real.pi_pos])
    simpa only [Real.exp_zero] using hh
  refine not_far_zero (h := h n) (y₃ := y₃) (hP rfl) (hN rfl)
    hExp.ne (by linarith [Real.exp_pos (-Real.pi*1)]) ?_ ?_ ?_ hζ hζI hnFar
  · rw [← hy₁,stripExp_zero_one,Complex.ofReal_one]
  · rw [← hy₂,stripExp_zero_zero,Complex.ofReal_neg,Complex.ofReal_one]
  · rw [← hy₃,stripExp_one]

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.protected_samples_no_swapped_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.protected_samples_no_swapped_input
