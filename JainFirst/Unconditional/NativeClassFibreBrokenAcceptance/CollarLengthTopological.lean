module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Reparametrize an existing interval collar by an existing neck-ray
homeomorphism. The abstract proof only uses its two limit directions and
never duplicates the established reciprocal-neck arithmetic. -/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

set_option autoImplicit false
set_option Elab.async false

/-- The same chart in neck length is continuous, injective, converges at
arbitrarily long lengths, and covers the tail of every converging sequence. -/
theorem collar_length_convergence_and_coverage
    {S : Type*} [TopologicalSpace S] {ε N : ℝ} {U : Set S}
    (e : Ioo (0 : ℝ) ε ≃ₜ U) (k : Ioo (0 : ℝ) ε ≃ₜ Ioi N)
    (a₀ : Ioo (0 : ℝ) ε) (converges : (ℕ → S) → Prop)
    (hTail : ∀ u v, (∀ᶠ m in atTop, u m = v m) → converges u → converges v)
    (hEnter : ∀ u, converges u → ∀ᶠ m in atTop, u m ∈ U)
    (hCrit : ∀ a : ℕ → Ioo (0 : ℝ) ε,
      Tendsto (fun m ↦ (a m).val) atTop (𝓝 0) ↔ converges (fun m ↦ (e (a m)).val))
    (hTo : ∀ a : ℕ → Ioo (0 : ℝ) ε,
      Tendsto (fun m ↦ (a m).val) atTop (𝓝 0) →
        Tendsto (fun m ↦ (k (a m)).val) atTop atTop)
    (hFrom : ∀ b : ℕ → Ioi N, Tendsto (fun m ↦ (b m).val) atTop atTop →
      Tendsto (fun m ↦ (k.symm (b m)).val) atTop (𝓝 0)) :
    ∃ glue : ℝ → S,
      (∀ R (hR : N < R), glue R = (e (k.symm ⟨R,hR⟩)).val) ∧
      ContinuousOn glue (Ioi N) ∧ InjOn glue (Ioi N) ∧
      (∀ R : ℕ → ℝ, (∀ m, N < R m) → Tendsto R atTop atTop →
        converges (fun m ↦ glue (R m))) ∧
      ∀ seq, converges seq →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, N < R ∧ R₁ < R ∧ glue R = seq m := by
  classical
  let glue : ℝ → S := fun R ↦ if hR : N < R then (e (k.symm ⟨R,hR⟩)).val else (e a₀).val
  have hg (R : ℝ) (hR : N < R) : glue R = (e (k.symm ⟨R,hR⟩)).val := dite_eq_left hR
  refine ⟨glue,hg,?_,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.2
    exact (continuous_subtype_val.comp (e.continuous.comp k.symm.continuous)).congr
      (fun R ↦ (hg R.val R.property).symm)
  · intro R hR S' hS h
    have hE : e (k.symm ⟨R,hR⟩) = e (k.symm ⟨S',hS⟩) :=
      Subtype.ext ((hg R hR).symm.trans (h.trans (hg S' hS)))
    exact congrArg Subtype.val (k.symm.injective (e.injective hE))
  · intro R hR hLong
    let r : ℕ → Ioi N := fun m ↦ ⟨R m,hR m⟩
    let a : ℕ → Ioo (0 : ℝ) ε := k.symm ∘ r
    exact hTail (fun m ↦ (e (a m)).val) (fun m ↦ glue (R m))
      (Eventually.of_forall (fun m ↦ (hg (R m) (hR m)).symm))
      ((hCrit a).1 (hFrom r hLong))
  · intro seq hSeq R₁
    let a : ℕ → Ioo (0 : ℝ) ε :=
      fun m ↦ if hm : seq m ∈ U then e.symm ⟨seq m,hm⟩ else a₀
    have hEq : ∀ᶠ m in atTop, seq m = (e (a m)).val := by
      filter_upwards [hEnter seq hSeq] with m hm
      change seq m = (e (if hm : seq m ∈ U then e.symm ⟨seq m,hm⟩ else a₀)).val
      rw [dite_eq_left hm,e.apply_symm_apply]
    have hInf := hTo a ((hCrit a).2 (hTail seq _ hEq hSeq))
    filter_upwards [hEq,hInf.eventually (eventually_gt_atTop R₁)] with m hm hR
    let R := k (a m)
    refine ⟨R.val,R.property,hR,?_⟩
    rw [hg _ R.property]
    change (e (k.symm (k (a m)))).val = seq m
    rw [k.symm_apply_apply]
    exact hm.symm

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.collar_length_convergence_and_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.collar_length_convergence_and_coverage
