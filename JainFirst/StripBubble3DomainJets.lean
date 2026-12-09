module

public import JainFirst.HigherJetInteriorCoordinates

/-!
# Interior jets for domain-dependent coefficients

The local cutoff and nonlinear estimates also apply to a coefficient field on
the product of the source and target. Compact gradient bounds give every jet
on a fixed compact source window. No constancy in the source is required.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.HigherConvergence

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smoothly converging domain-dependent local coefficients and compact first
derivative bounds give all interior jets on each fixed compact source window. -/
theorem exists_uniform_interior_jets_of_domain_data
    {Ω : Opens ℂ} (hΩ : IsCompact (closure (Ω : Set ℂ)))
    {U C : Set V} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {A : ℕ → ℂ × V → V →L[ℝ] V} {A₀ : ℂ × V → V →L[ℝ] V} {u : ℕ → ℂ → V}
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (univ ×ˢ U))
    (hA₀ : ContDiffOn ℝ ∞ A₀ (univ ×ˢ U))
    (hconv : ∀ k : ℕ, ∀ x ∈ univ ×ˢ U, TendstoContDiffAt ℝ k A A₀ atTop x)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) Ω) (hm : ∀ n, MapsTo (u n) Ω C)
    (hCR : ∀ n, ∀ z ∈ Ω,
      fderiv ℝ (u n) z I = A n (z, u n z) (fderiv ℝ (u n) z 1))
    (hsq : ∀ n, ∀ z ∈ Ω, ∀ v, A n (z, u n z) (A n (z, u n z) v) = -v)
    (hgrad : ∀ K ⊆ (Ω : Set ℂ), IsCompact K →
      ∃ B, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (u n) z‖ ≤ B := by
  obtain ⟨B, B₀, hB, hB₀, heq, -, hc, hb⟩ :=
    exists_uniform_smooth_cutoff_family (isOpen_univ.prod hU) (hΩ.prod hC)
      (prod_mono (subset_univ _) hCU) hA hA₀ hconv
  have hBu (n : ℕ) (z : ℂ) (hz : z ∈ Ω) : B n (z, u n z) = A n (z, u n z) :=
    (heq _ ⟨subset_closure hz, hm n hz⟩).self_of_nhds n
  have hsqB (n : ℕ) (z : ℂ) (hz : z ∈ Ω) (v : V) :
      B n (z, u n z) (B n (z, u n z) v) = -v := by
    rw [hBu n z hz]
    exact hsq n z hz v
  have hw (n : ℕ) : IsWeakCauchyRiemannOn 3 Ω (fun z y ↦ B n (z, y)) 0 (u n) :=
    isWeakCauchyRiemannOn_of_contDiffOn ((hu n).of_le (by simp)) (fun z hz ↦ by
      rw [hCR n z hz, ← hBu n z hz, hsqB n z hz]
      exact add_neg_cancel _)
  have hJ2 (n : ℕ) : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      B n (z, u n z) * B n (z, u n z) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact ContinuousLinearMap.ext fun v ↦ hsqB n z hz v
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  intro k
  rcases k with _ | k
  · obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn continuousOn_id
    exact ⟨D, fun n z hz ↦ by
      rw [norm_iteratedFDeriv_zero]
      exact hD _ (hm n (hKΩ hz))⟩
  obtain ⟨D, hD⟩ := TauCeti.exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
    (Ω := Ω) (p := 3) (ℓ := k + 1) (J := fun n z y ↦ B n (z, y))
    (η := fun _ _ _ ↦ (0 : V)) (u := u) (by norm_num) (by norm_num) (by omega)
    (fun n ↦ (hB n).of_le (by simp)) (fun _ ↦ contDiff_const)
    (hb (k + 1)) (fun L hL ↦ ⟨0, fun n i hi x hx ↦ by simp⟩) hJ2 hw
    (fun Q hQΩ _ ↦ ⟨C, hC, fun n ↦ (hm n).mono_left hQΩ⟩) hgrad hWc hWΩ
  obtain ⟨M, hM⟩ := TauCeti.exists_eNorm_iteratedFDeriv_le_mul_eLpNormWkp
    (F := V) (Ω := W) (p := 3) (by norm_num) (k + 1) hK hKW
  refine ⟨(M * D : ℝ≥0), fun n z hz ↦ ?_⟩
  have hb' := (hM (u n) (((hu n).mono (subset_closure.trans hWΩ)).of_le (by simp)) z hz).trans
    (mul_le_mul_right (hD n) _)
  rw [← ofReal_norm, ← ENNReal.coe_mul] at hb'
  exact ENNReal.ofReal_le_coe.1 hb'

end JainFirst.HigherConvergence
