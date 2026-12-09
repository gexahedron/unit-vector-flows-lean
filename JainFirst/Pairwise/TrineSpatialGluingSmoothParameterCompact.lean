module

public import JainFirst.Pairwise.TrineSpatialGluingParameterReadout
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import all TauCeti.Analysis.Calculus.ContinuousMap.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth parameter families on a compact spatial window

Joint smoothness up to the boundary of the physical strip gives smooth
parameter dependence in the uniform norm on each fixed compact window.
No bound on derivatives on the entire noncompact strip is required.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E Z F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set Z} [CompactSpace K]
  {U : Set E} {S : Set Z}

omit [NormedSpace ℝ E] [NormedSpace ℝ Z] [NormedSpace ℝ F] [CompactSpace K] in
/-- Continuity of a parameter family in the uniform norm follows from
joint continuity on an open parameter domain and a compact base. -/
theorem continuousOn_spatialGluingSmoothParameterCompact
    (_hU : IsOpen U) (hKS : K ⊆ S)
    (H : E × Z → F) (hH : ContinuousOn H (U ×ˢ S))
    (f : E → C(K,F)) (hf : ∀ a ∈ U, ∀ z : K, f a z = H (a,z)) :
    ContinuousOn f U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := hH.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
    (fun p : U × K ↦ ⟨p.1.property,hKS p.2.property⟩)
  exact h.congr (fun p ↦ (hf p.1 p.1.property p.2).symm)

/-- A smooth finite-dimensional spatial family induces a smooth family
of continuous functions on every fixed compact window. The functions
are differentiated only in the parameter variables. -/
theorem contDiffOn_spatialGluingSmoothParameterCompact_nat
    (hU : IsOpen U) (hS : UniqueDiffOn ℝ S) (hKS : K ⊆ S)
    (n : ℕ) (H : E × Z → F) (hH : ContDiffOn ℝ n H (U ×ˢ S))
    (f : E → C(K,F)) (hf : ∀ a ∈ U, ∀ z : K, f a z = H (a,z)) :
    ContDiffOn ℝ n f U := by
  classical
  induction n generalizing F with
  | zero =>
      exact contDiffOn_zero.mpr
        (continuousOn_spatialGluingSmoothParameterCompact hU hKS H hH.continuousOn f hf)
  | succ n ih =>
      simp only [Nat.cast_add, Nat.cast_one] at hH ⊢
      let T : Set (E × Z) := U ×ˢ S
      have hT : UniqueDiffOn ℝ T := hU.uniqueDiffOn.prod hS
      let dH : E × Z → E →L[ℝ] F := fun p ↦
        (fderivWithin ℝ H T p).comp (ContinuousLinearMap.inl ℝ E Z)
      have hdH : ContDiffOn ℝ n dH T := by
        have hd := hH.fderivWithin (m := n) hT (by rfl)
        exact hd.clm_comp contDiffOn_const
      have hdc (a : E) (ha : a ∈ U) : Continuous (fun z : K ↦ dH (a,z)) :=
        hdH.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_subtype_val)
          (fun z ↦ ⟨ha,hKS z.property⟩)
      let g : E → C(K,E →L[ℝ] F) := fun a ↦
        if ha : a ∈ U then ⟨fun z ↦ dH (a,z),hdc a ha⟩ else 0
      have hgEq (a : E) (ha : a ∈ U) (z : K) : g a z = dH (a,z) := by
        simp only [g,dite_eq_left ha]
        rfl
      have hg : ContDiffOn ℝ n g U := ih dH hdH g hgEq
      let A : E → E →L[ℝ] C(K,F) := fun a ↦
        (ContinuousMap.applyContinuousLinearMap (g a)).comp
          (ContinuousLinearMap.const ℝ K)
      have hA : ContDiffOn ℝ n A U := by
        have happ : ContDiffOn ℝ n
            (fun a ↦ ContinuousMap.applyContinuousLinearMap (g a)) U := by
          let M : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) :=
            ContinuousMap.applyContinuousLinearMap
          have hM : ContDiff ℝ n (M : C(K,E →L[ℝ] F) → C(K,E) →L[ℝ] C(K,F)) :=
            ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K,E →L[ℝ] F))
              (F := C(K,E) →L[ℝ] C(K,F)) (n := n) M
          exact hM.comp_contDiffOn hg
        exact happ.clm_comp (contDiffOn_const
          (c := (ContinuousLinearMap.const ℝ K : E →L[ℝ] C(K,E))))
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (𝕜 := ℝ) (n := n) hU.uniqueDiffOn).mpr
      refine ⟨by simp, A,hA,?_⟩
      intro a ha
      apply HasFDerivAt.hasFDerivWithinAt
      apply ContinuousMap.hasFDerivAt_of_apply
      · filter_upwards [hU.mem_nhds ha] with x hx
        intro z
        have hd : HasFDerivWithinAt H (fderivWithin ℝ H T (x,z)) T (x,z) :=
          ((hH.differentiableOn (by simp)) (x,z) ⟨hx,hKS z.property⟩).hasFDerivWithinAt
        have hi : HasFDerivAt (fun y : E ↦ (y,(z : Z)))
            (ContinuousLinearMap.inl ℝ E Z) x := by
          have hid : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] Z) =
              ContinuousLinearMap.inl ℝ E Z := by
            ext v <;> rfl
          rw [← hid]
          exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const (z : Z) x)
        have hmap : MapsTo (fun y : E ↦ (y,(z : Z))) U T :=
          fun y hy ↦ ⟨hy,hKS z.property⟩
        have hp : HasFDerivAt (fun y : E ↦ H (y,(z : Z))) (dH (x,z)) x :=
          (hd.comp x (hi.hasFDerivWithinAt (s := U)) hmap).hasFDerivAt (hU.mem_nhds hx)
        rw [hgEq x hx z]
        apply hp.congr_of_eventuallyEq
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hf y hy z
      · exact hg.continuousOn.continuousAt (hU.mem_nhds ha)

/-- Infinite differentiability version of compact spatial parameter
currying, retaining the original functions on the parameter domain. -/
theorem contDiffOn_spatialGluingSmoothParameterCompact
    (hU : IsOpen U) (hS : UniqueDiffOn ℝ S) (hKS : K ⊆ S)
    (H : E × Z → F) (hH : ContDiffOn ℝ ∞ H (U ×ˢ S))
    (f : E → C(K,F)) (hf : ∀ a ∈ U, ∀ z : K, f a z = H (a,z)) :
    ContDiffOn ℝ ∞ f U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_spatialGluingSmoothParameterCompact_nat hU hS hKS n H
    (hH.of_le (by simp)) f hf

end JainFirst.Floer.V4
