module

public import JainFirst.HigherConvergenceLocal
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Regularity of limits from local eventual jets

The local convergence theorem determines the derivatives of a pointwise limit.
The uniform limit differentiation theorem additionally proves that this limit
is C¹, even when smoothness of the approximating maps holds only locally on tails.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Convergence of first jets is convergence of the usual real derivatives. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_first_jets
    {u : ℕ → ℂ → F} {v : ℂ → F} {U : Set ℂ}
    (h : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ 1 (u n))
      (iteratedFDeriv ℝ 1 v) atTop U) :
    TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop U := by
  let L := continuousMultilinearCurryFin1 ℝ ℂ F
  have heq (f : ℂ → F) (z : ℂ) : L (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z := by
    ext a
    simp [L]
  simpa only [Function.comp_def, heq] using
    L.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h

/-- A pointwise limit with local eventual smoothness and local eventual bounds
on all jets is C¹ on the open source. No regularity of the limit is assumed. -/
theorem contDiffOn_one_of_local_jet_bounds
    {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℂ → F} {v : ℂ → F}
    (hlim : ∀ z ∈ U, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hsm : ∀ x ∈ U, ∃ r > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) (ball x r))
    (hbd : ∀ x ∈ U, ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ closedBall x r, ‖iteratedFDeriv ℝ k (u n) z‖ ≤ B) :
    ContDiffOn ℝ 1 v U := by
  have hj := tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    (D := univ) isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ))
    uniqueDiffOn_univ (by simp) hU
    (fun z hz ↦ hlim z hz.2)
    (fun x hx ↦ by simpa only [univ_inter] using hsm x hx.2)
    (fun x hx ↦ by simpa only [univ_inter, iteratedFDerivWithin_univ] using hbd x hx.2) 1
  have hder := tendstoLocallyUniformlyOn_fderiv_of_first_jets
    (by simpa only [univ_inter, iteratedFDerivWithin_univ] using hj)
  have hlocal (x : ℂ) (hx : x ∈ U) : ∃ T : Set ℂ, IsOpen T ∧ x ∈ T ∧ T ⊆ U ∧
      DifferentiableOn ℝ v T ∧ ContinuousOn (fderiv ℝ v) T := by
    obtain ⟨r, hr, hs⟩ := hsm x hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    let T := U ∩ ball x r
    have hT : IsOpen T := hU.inter isOpen_ball
    have hshift : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ h ↦ Nat.add_lt_add_right h _
    have hconv := (hder.comp_tendsto hshift.tendsto_atTop).mono
      (show T ⊆ U from inter_subset_left)
    have hf (n : ℕ) : ContDiffOn ℝ ∞ (u (n + N)) T :=
      (hN _ (Nat.le_add_left _ _)).mono inter_subset_right
    refine ⟨T, hT, ⟨hx, mem_ball_self hr⟩, inter_subset_left, ?_, ?_⟩
    · intro z hz
      exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hT hconv
        (fun n y hy ↦ ((hf n).contDiffAt (hT.mem_nhds hy)).differentiableAt
          (by simp) |>.hasFDerivAt)
        (fun y hy ↦ (hlim y hy.1).comp hshift.tendsto_atTop) hz).differentiableAt
          |>.differentiableWithinAt
    · exact hconv.continuousOn (Eventually.of_forall fun n ↦
        (hf n).continuousOn_fderiv_of_isOpen hT (by simp)).frequently
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2
  refine ⟨?_, by simp, contDiffOn_zero.2 ?_⟩
  · intro x hx
    obtain ⟨T, hT, hxT, hTU, hd, -⟩ := hlocal x hx
    exact (hd x hxT).differentiableAt (hT.mem_nhds hxT) |>.differentiableWithinAt
  · intro x hx
    obtain ⟨T, hT, hxT, hTU, -, hc⟩ := hlocal x hx
    exact (hc.continuousAt (hT.mem_nhds hxT)).continuousWithinAt

end JainFirst.HigherConvergence
