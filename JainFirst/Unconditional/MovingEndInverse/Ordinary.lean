module

public import JainFirst.Unconditional.MovingEndInverse.Uniform

/-! Recover the ordinary component using the physical phase pulled back by its actual insertion. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.MovingEndInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Pulling the test through the insertion accounts for the smooth weight
on the entire test window. The kernel of the physical test stays fixed. -/
theorem ordinary_solution [CompleteSpace Y]
    (D : U →L[ℝ] Y) (I : Y →L[ℝ] U) (hI : D.comp I = ContinuousLinearMap.id ℝ Y)
    (hfin : FiniteDimensional ℝ D.ker) (hdim : Module.finrank ℝ D.ker ≤ 1)
    (o : U) (ho : D o = 0)
    (phase : X →L[ℝ] ℝ) (put : U →L[ℝ] X) (cut : X →L[ℝ] U)
    (hcut : ∀ x, phase (put (cut x)) = phase x)
    {c B : ℝ} (hc : c ≠ 0) (hB : 0 ≤ B)
    (hb : ‖c • phase.comp put‖ ≤ B) (h : |c * phase (put o) - 1| ≤ 1 / 2) :
    ∃ S : Y →L[ℝ] U, D.comp S = ContinuousLinearMap.id ℝ Y ∧
      (∀ y, phase (put (S y)) = 0) ∧ (∀ x, phase x = 0 → S (D (cut x)) = cut x) ∧
      ‖S‖ ≤ (1 + 2 * (‖o‖ + 2 * ‖I‖) * B) * (2 * ‖I‖) := by
  let L := phase.comp put
  let J := (ContinuousLinearMap.id ℝ ℝ).smulRight o
  have hj (r : ℝ) : J r = r • o := rfl
  have hc' : ‖J‖ ≤ ‖o‖ := by
    refine J.opNorm_le_bound (norm_nonneg o) ?_
    intro r
    rw [hj,norm_smul,mul_comm]
  have hzero : D.comp J = 0 := by
    apply ContinuousLinearMap.ext
    intro r
    rw [ContinuousLinearMap.comp_apply,hj,map_smul,ho,smul_zero]
    rfl
  have hphase : ‖(c • L).comp J - ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro r
    change ‖c * phase (put (J r)) - r‖ ≤ _
    rw [hj,map_smul,map_smul,smul_eq_mul,show c * (r * phase (put o)) - r =
        (c * phase (put o) - 1) * r by ring,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  obtain ⟨S,hS,hRange,hInj,_,_,hs⟩ :=
    exists_onePhaseInverse_of_approximate_splice D I L J c ‖I‖ B ‖o‖ hc
      (norm_nonneg I) hB le_rfl (by rw [hI,sub_self,norm_zero]; norm_num)
      hfin hdim hb hc' (by rw [hzero,norm_zero]; norm_num)
      (by rw [hzero,norm_zero,mul_zero,mul_zero,add_zero]; exact hphase)
  have hz (y) : S y ∈ L.ker := hRange ▸ (show S y ∈ S.range from ⟨y,rfl⟩)
  refine ⟨S,hS,hz,?_,hs⟩
  intro x hx
  exact hInj (hz _) (show L (cut x) = 0 from (hcut x).trans hx) (DFunLike.congr_fun hS _)

/-- On the other patches the phase vanishes for every inserted source. -/
theorem pullback_on_sole_patch {ι : Type} [Fintype ι] {Z : ι → Type}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (phase : X →L[ℝ] ℝ) (cut : ∀ i, X →L[ℝ] Z i) (put : ∀ i, Z i →L[ℝ] X)
    (hp : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X)
    (j : ι) (h : ∀ i, i ≠ j → ∀ u, phase (put i u) = 0) (x : X) :
    phase (put j (cut j x)) = phase x := by
  have hs : ∑ i, phase (put i (cut i x)) = phase x := by
    have hh := DFunLike.congr_fun hp x
    rw [sum_apply] at hh
    simpa only [map_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
      congrArg phase hh
  rw [Finset.sum_eq_single j (fun i _ hi ↦ h i hi _) (fun hj ↦ (hj (Finset.mem_univ _)).elim)] at hs
  exact hs

end JainFirst.Unconditional.MovingEndInverse
