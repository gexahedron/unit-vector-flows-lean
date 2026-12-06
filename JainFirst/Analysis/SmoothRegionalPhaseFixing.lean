module

public import JainFirst.Analysis.SmoothLocalActionFromObservations
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Smooth phase fixing in the original regional zero action

An actual normalized time derivative makes the phase equation
nondegenerate. The parameterized implicit-function theorem constructs
one open neighbourhood on which its phase-fixing time is C∞.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false

variable {X Y M : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace M]
  {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hzero : f 0 = 0}
  {physical : X → M} {shift : ℝ → M → M}

/-- A smooth choice of phase-fixing time for the same regional action,
with validity in its original domain and the exact linear phase zero. -/
structure SmoothRegionalPhaseFixing
    (T : SmoothRegionalZeroAction f D U hzero physical shift) (slice : X →L[ℝ] ℝ) where
  neighborhood : Set D.ker
  neighborhood_open : IsOpen neighborhood
  neighborhood_zero : (0 : D.ker) ∈ neighborhood
  time : D.ker → ℝ
  time_smooth : ContDiffOn ℝ ∞ time neighborhood
  time_zero : time 0 = 0
  valid : ∀ k ∈ neighborhood, (time k,k) ∈ T.domain
  phase_zero : ∀ k ∈ neighborhood,
    slice ((T.chart.symm (T.action (time k,k)) : ↥{x | f x = 0}) : X) = 0

namespace SmoothRegionalZeroAction

omit [TopologicalSpace M] in
/-- The actual normalized orbit derivative constructs an all-orders
smooth phase-fixing time on one open neighbourhood for the supplied
regional zero action. -/
theorem exists_smoothRegionalPhaseFixing [CompleteSpace X]
    (T : SmoothRegionalZeroAction f D U hzero physical shift) (slice : X →L[ℝ] ℝ)
    (orbit : X)
    (hCurve : HasDerivAt
      (fun a : ℝ ↦ ((T.chart.symm (T.action (a,0)) : ↥{x | f x = 0}) : X)) orbit 0)
    (hNorm : slice orbit = 1) : Nonempty (SmoothRegionalPhaseFixing T slice) := by
  have : CompleteSpace D.ker := D.isClosed_ker.completeSpace_coe
  let S : Set (D.ker × ℝ) := Prod.swap ⁻¹' T.domain
  let F (q : D.ker × ℝ) : ℝ :=
    slice ((T.chart.symm (T.action (q.2,q.1)) : ↥{x | f x = 0}) : X)
  have hS : IsOpen S := T.domain_open.preimage continuous_swap
  have hS₀ : (0 : D.ker × ℝ) ∈ S := T.domain_zero
  have hState : ContDiffOn ℝ ∞
      (fun q : D.ker × ℝ ↦ ((T.chart.symm (T.action (q.2,q.1)) : ↥{x | f x = 0}) : X)) S :=
    T.state_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hq ↦ hq)
  have hF : ContDiffOn ℝ ∞ F S := slice.contDiff.comp_contDiffOn hState
  have hAt : ContDiffAt ℝ ∞ F (0 : D.ker × ℝ) :=
    hF.contDiffAt (hS.mem_nhds hS₀)
  have hF₀ : F (0 : D.ker × ℝ) = 0 := by
    change slice ((T.chart.symm (T.action (0,0)) : ↥{x | f x = 0}) : X) = 0
    rw [T.action_zero 0 T.base_zero,T.inverse_zero]
    exact map_zero slice
  let timeDerivative := (fderiv ℝ F (0 : D.ker × ℝ)).comp (ContinuousLinearMap.inr ℝ D.ker ℝ)
  have hPartial : HasFDerivAt (fun a : ℝ ↦ F (0,a)) timeDerivative 0 :=
    (hAt.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (0 : D.ker) (0 : ℝ))
  have hComp := slice.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hCurve
  rw [hNorm] at hComp
  have hUnit : timeDerivative 1 = 1 := hPartial.hasDerivAt.unique hComp
  have hId : timeDerivative = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext_ring (hUnit.trans (ContinuousLinearMap.id_apply 1).symm)
  have hInv : timeDerivative.IsInvertible := by
    rw [hId]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let α := hAt.implicitFunction hn hInv
  have hα₀ : α 0 = 0 := hAt.implicitFunction_apply_self hn hInv
  obtain ⟨K,hK,hK₀,hSmooth⟩ :=
    hF.exists_isOpen_contDiffOn_implicitFunction hS hS₀ hn hInv
  have hαSmooth : ContDiffOn ℝ ∞ α K := hSmooth
  have hEquation : ∀ᶠ k : D.ker in 𝓝 0, F (k,α k) = 0 := by
    have h := hAt.eventually_apply_implicitFunction hn hInv
    rw [hF₀] at h
    exact h
  have hTime : ContinuousAt α 0 :=
    (hαSmooth.contDiffAt (hK.mem_nhds hK₀)).continuousAt
  have hPair : ContinuousAt (fun k : D.ker ↦ (α k,k)) 0 :=
    hTime.prodMk continuousAt_id
  have hValid : ∀ᶠ k : D.ker in 𝓝 0, (α k,k) ∈ T.domain := by
    apply hPair.preimage_mem_nhds
    apply T.domain_open.mem_nhds
    rw [hα₀]
    exact T.domain_zero
  obtain ⟨W,hWSub,hW,hW₀⟩ := mem_nhds_iff.1 (hValid.and hEquation)
  exact ⟨{
    neighborhood := K ∩ W
    neighborhood_open := hK.inter hW
    neighborhood_zero := ⟨hK₀,hW₀⟩
    time := α
    time_smooth := hαSmooth.mono inter_subset_left
    time_zero := hα₀
    valid := fun k hk ↦ (hWSub hk.2).1
    phase_zero := fun k hk ↦ (hWSub hk.2).2
  }⟩

end SmoothRegionalZeroAction

end JainFirst.Analysis
