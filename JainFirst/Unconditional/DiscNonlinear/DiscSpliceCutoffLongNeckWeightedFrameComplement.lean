module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-! The finite real-fibre extension of an already given nodal
Lagrangian column.  There are no strip, disc, cutoff, or Sobolev
definitions in this module. -/

@[expose] public noncomputable section

open Function Module Set TauCeti

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {N X : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The normal column is the original physical complex structure applied
to the very same nodal column. -/
def markedNodalFullFrame (A : N →L[ℝ] X) (J : X →L[ℝ] X) : (N × N) →L[ℝ] X :=
  A.coprod (J.comp A)

theorem markedNodalFullFrame_invertible_at_lagrangian
    (Ω : SymplecticForm X) (J : AlmostComplexStructure X) (hJ : Ω.Compatible J)
    (Λ : Submodule ℝ X) (hΛ : Ω.IsLagrangian Λ) (A : N →L[ℝ] X)
    (hAi : Injective A) (hA : A.range = Λ) :
    (markedNodalFullFrame A J.toLinearMap.toContinuousLinearMap).IsInvertible := by
  let F := markedNodalFullFrame A J.toLinearMap.toContinuousLinearMap
  have hMem (v : N) : A v ∈ Λ := by
    rw [← hA]
    exact LinearMap.mem_range_self A.toLinearMap v
  have hInj : Injective F.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro z hz
    have hEq : A z.1 + J (A z.2) = 0 := hz
    have hY : J (A z.2) = -A z.1 := eq_neg_of_add_eq_zero_right hEq
    have hL : J (A z.2) ∈ Λ := by
      rw [hY]
      exact Λ.neg_mem (hMem z.1)
    have hV : A z.2 = 0 := by
      by_contra hn
      have hpos := hJ.tames (A z.2) hn
      exact (ne_of_gt hpos) (hΛ.symplecticForm_apply_eq_zero (hMem z.2) hL)
    have hw : z.2 = 0 := hAi (hV.trans (map_zero A).symm)
    have hU : A z.1 = 0 := by simpa only [hV,J.apply_zero,add_zero] using hEq
    exact Prod.ext (hAi (hU.trans (map_zero A).symm)) hw
  have hRank : finrank ℝ Λ = finrank ℝ N := by
    rw [← hA]
    exact LinearMap.finrank_range_of_inj (f := A.toLinearMap) hAi
  have hDim : finrank ℝ (N × N) = finrank ℝ X := by
    rw [Module.finrank_prod, ← hRank]
    have h := hΛ.two_mul_finrank
    omega
  have hSur : Surjective F.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  exact ⟨(LinearEquiv.ofBijective F.toLinearMap ⟨hInj,hSur⟩).toContinuousLinearEquiv,rfl⟩

omit [FiniteDimensional ℝ N] [FiniteDimensional ℝ X] in
theorem markedNodalFullFrame_continuousOn {Y : Type} [TopologicalSpace Y]
    {S : Set Y} {A : Y → N →L[ℝ] X} {J : Y → X →L[ℝ] X}
    (hA : ContinuousOn A S) (hJ : ContinuousOn J S) :
    ContinuousOn (fun q ↦ markedNodalFullFrame (A q) (J q)) S := by
  exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp_continuousOn
    (hA.prodMk (hJ.clm_comp hA))


omit [FiniteDimensional ℝ N] in
/-- Normalization by any fixed fibre equivalence gives the usual
Neumann criterion, without changing the source norms. -/
theorem markedNodalFullFrame_invertible_of_normalized_lt_one
    (F : (N × N) →L[ℝ] X) (e₀ : (N × N) ≃L[ℝ] X)
    (h : ‖F.comp (e₀.symm : X →L[ℝ] (N × N)) - ContinuousLinearMap.id ℝ X‖ < 1) :
    F.IsInvertible := by
  let L := F.comp (e₀.symm : X →L[ℝ] (N × N))
  have hT : ‖(1 : X →L[ℝ] X) - L‖ < 1 := by
    rw [norm_sub_rev,ContinuousLinearMap.one_def]
    exact h
  have hUnits : IsUnit L := by
    refine ⟨Units.oneSub (1 - L) hT,?_⟩
    rw [Units.val_oneSub, sub_sub_cancel]
  obtain ⟨u,hu⟩ := hUnits
  have hiL : L.IsInvertible := ⟨ContinuousLinearEquiv.unitsEquiv _ _ u,hu⟩
  exact ContinuousLinearMap.isInvertible_comp_equiv.mp hiL

/-- If the first column of an invertible full frame lies in a
Lagrangian plane, it spans that plane, by the actual rank. -/
theorem markedNodalFullFrame_range_eq_of_invertible
    (Ω : SymplecticForm X) (Λ : Submodule ℝ X) (hΛ : Ω.IsLagrangian Λ)
    (A : N →L[ℝ] X) (J : X →L[ℝ] X)
    (hFull : (markedNodalFullFrame A J).IsInvertible) (hLe : A.range ≤ Λ) :
    A.range = Λ := by
  obtain ⟨e,he⟩ := hFull
  have hAi : Injective A := by
    intro v w hv
    have hEq : e (v,0) = e (w,0) := by
      change ((e : (N × N) →L[ℝ] X) (v,0)) = ((e : (N × N) →L[ℝ] X) (w,0))
      rw [he]
      simpa only [markedNodalFullFrame,ContinuousLinearMap.coprod_apply,ContinuousLinearMap.comp_apply,
        map_zero,add_zero] using hv
    exact congrArg Prod.fst (e.injective hEq)
  have hDim := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hDim
  apply Submodule.eq_of_le_of_finrank_eq hLe
  rw [show finrank ℝ A.range = finrank ℝ N from LinearMap.finrank_range_of_inj hAi]
  have heq := hΛ.two_mul_finrank
  omega

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_invertible_at_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_invertible_at_lagrangian

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_continuousOn

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_invertible_of_normalized_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_invertible_of_normalized_lt_one

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_range_eq_of_invertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalFullFrame_range_eq_of_invertible
