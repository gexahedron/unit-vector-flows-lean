module

public import JainFirst.UniformHigherJetEstimates
public import JainFirst.HigherConvergenceLocal
import JainFirst.BoundaryBootstrap
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Complex.Convex

/-!
# Higher convergence on strip boundary windows

The quantitative nonlinear estimates from HJ3 upgrade compact first-derivative
bounds to bounds for every within derivative. The existing closed-source jet
convergence theorem then upgrades the value limit along the same sequence.
The equation and the adapted reflection condition may depend on source time.
Only the real-axis values enter the reflection condition.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.StripCompactness

local notation "ℍ" => (Set.ofPred (fun z : ℂ ↦ 0 ≤ Complex.im z))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V}

/-- On an adapted strip boundary window, pointwise convergence and compact gradient
bounds imply local uniform convergence of every canonical within derivative. The
higher bounds are obtained from HJ3 rather than supplied as hypotheses. The entire
sequence converges, so no further choice of a subsequence is required. -/
theorem higher_convergence_on_boundary_window
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    {v : ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ∞ (fun p : ℂ × V ↦ J n p.1 p.2))
    (hη : ∀ n, ContDiff ℝ ∞ (fun p : ℂ × V ↦ η n p.1 p.2))
    (hBJ : ∀ k : ℕ, ∀ K : Set (ℂ × V), IsCompact K →
      ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ i (fun p : ℂ × V ↦ J n p.1 p.2) p‖ ≤ B)
    (hBη : ∀ k : ℕ, ∀ K : Set (ℂ × V), IsCompact K →
      ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ i (fun p : ℂ × V ↦ η n p.1 p.2) p‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ ℍ),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn 4 ((Ω : Set ℂ) ∩ ℍ) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ w,
      R (J n s (u n s) w) = -J n s (u n s) (R w))
    {K : Set V} (hK : IsCompact K) (huK : ∀ n, MapsTo (u n) ((Ω : Set ℂ) ∩ ℍ) K)
    (hC : ∀ Q ⊆ (Ω : Set ℂ) ∩ ℍ, IsCompact Q →
      ∃ C : ℝ, ∀ n, ∀ z ∈ Q,
        ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ ℍ) z‖ ≤ C)
    (hlim : ∀ z ∈ (Ω : Set ℂ) ∩ ℍ, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (u n) ℍ)
      (iteratedFDerivWithin ℝ k v ℍ) atTop ((Ω : Set ℂ) ∩ ℍ) := by
  have hsm (n : ℕ) : ContDiffOn ℝ ∞ (u n) ((Ω : Set ℂ) ∩ ℍ) :=
    contDiffOn_of_isWeakCauchyRiemannOn_halfPlane (by norm_num : (2 : ℝ≥0∞) < 4)
      isOpen_univ (hJ n).contDiffOn (hη n).contDiffOn (fun _ _ ↦ mem_univ _)
      (hJ2 n) hR (huR n) (hJR n) (hu n)
  have hjets (Q : Set ℂ) (hQ : IsCompact Q) (hQΩ : Q ⊆ (Ω : Set ℂ) ∩ ℍ) :=
    exists_uniform_halfPlane_jets_of_gradient_bounds hR hΩ
      (by norm_num : (2 : ℝ≥0∞) < 4) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
      hJ hη hBJ hBη hJ2 hu huR hJR
      (fun Q hQ _ ↦ ⟨K, hK, fun n ↦ (huK n).mono_left hQ⟩) hC hQ hQΩ
  have hthick : ℍ ⊆ closure (interior ℍ) := by
    simpa only [univ_inter] using subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
  have hresult := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    (isClosed_le continuous_const continuous_im) (convex_halfSpace_im_ge 0)
    (uniqueDiffOn_setOfPred_le_im 0) hthick Ω.isOpen
    (fun z hz ↦ hlim z ⟨hz.2, hz.1⟩) (u := u) (v := v) ?_ ?_
  · simpa only [inter_comm] using hresult
  · intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx.2
    exact ⟨r, hr, Eventually.of_forall fun n ↦ (hsm n).mono
      (fun y hy ↦ ⟨hball hy.2, hy.1⟩)⟩
  · intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx.2
    let Q := ℍ ∩ closedBall x (r / 2)
    have hQ : IsCompact Q := (isCompact_closedBall x (r / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall)
      inter_subset_right
    have hQΩ : Q ⊆ (Ω : Set ℂ) ∩ ℍ := fun y hy ↦
      ⟨hball (closedBall_subset_ball (half_lt_self hr) hy.2), hy.1⟩
    refine ⟨r / 2, half_pos hr, fun k ↦ ?_⟩
    obtain ⟨B, hB⟩ := hjets Q hQ hQΩ k
    refine ⟨B, Eventually.of_forall fun n y hy ↦ ?_⟩
    have h := hB n y hy
    rwa [inter_comm (Ω : Set ℂ) ℍ,
      iteratedFDerivWithin_inter (Ω.isOpen.mem_nhds (hQΩ hy).1)] at h

end JainFirst.StripCompactness
