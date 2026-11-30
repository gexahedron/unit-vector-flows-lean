module

public import JainFirst.HigherJetHalfPlaneCoordinates
public import JainFirst.StripBubble3DomainJets
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Boundary jets for source-dependent coordinate fields

The nonlinear half-plane estimate permits joint source and target dependence.
A compact cutoff localizes that estimate without changing the actual equation
or its real boundary reflection identity.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Topology

namespace JainFirst.HigherConvergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Local joint coefficient convergence and compact gradient bounds give every
within jet on a half-plane window, including its real edge. The reflection
identities are required only along the actual real trace. -/
theorem exists_uniform_halfPlane_jets_of_domain_data
    {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hΩc : IsCompact (closure (Ω : Set ℂ)))
    {U C : Set V} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {A : ℕ → ℂ × V → V →L[ℝ] V} {A₀ : ℂ × V → V →L[ℝ] V} {u : ℕ → ℂ → V}
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (univ ×ˢ U))
    (hA₀ : ContDiffOn ℝ ∞ A₀ (univ ×ˢ U))
    (hconv : ∀ k : ℕ, ∀ x ∈ univ ×ˢ U, TendstoContDiffAt ℝ k A A₀ atTop x)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hm : ∀ n, MapsTo (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hCR : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im},
      fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z I =
        A n (z, u n z)
          (fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z 1))
    (hsq : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ v,
      A n (z, u n z) (A n (z, u n z) v) = -v)
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hAR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v,
      R (A n (s, u n s) v) = -A n (s, u n s) (R v))
    (hgrad : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ B, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B := by
  obtain ⟨B, B₀, hB, -, heq, -, -, hb⟩ :=
    exists_uniform_smooth_cutoff_family (isOpen_univ.prod hU) (hΩc.prod hC)
      (prod_mono (subset_univ _) hCU) hA hA₀ hconv
  let S := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  have hS : UniqueDiffOn ℝ S := by
    dsimp only [S]
    rw [inter_comm]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hBu (n : ℕ) (z : ℂ) (hz : z ∈ S) : B n (z, u n z) = A n (z, u n z) :=
    (heq _ ⟨subset_closure hz.1, hm n hz⟩).self_of_nhds n
  have hsqB (n : ℕ) (z : ℂ) (hz : z ∈ S) (v : V) :
      B n (z, u n z) (B n (z, u n z) v) = -v := by
    rw [hBu n z hz]
    exact hsq n z hz v
  have hw (n : ℕ) : IsWeakCauchyRiemannOn 3 S (fun z y ↦ B n (z, y)) 0 (u n) := by
    let D := fderivWithin ℝ (u n) S
    have hD : ContinuousOn D S := (hu n).continuousOn_fderivWithin hS le_rfl
    have hi : ContDiffOn ℝ 1 (u n) (Opens.interior S) := (hu n).mono interior_subset
    have hw : HasWeakFDerivOn volume (Opens.interior S) (u n) D := by
      apply hi.hasWeakFDerivOn_fderiv.congr_ae_deriv
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
      exact (fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz)).symm
    apply isWeakCauchyRiemannOn_iff.2
    refine ⟨(hu n).continuousOn, (hu n).continuousOn.memLpLoc, D, hw, hD.memLpLoc, ?_⟩
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    change D z 1 + B n (z, u n z) (D z I) = 0
    rw [show D z I = A n (z, u n z) (D z 1) from hCR n z (interior_subset hz),
      ← hBu n z (interior_subset hz), hsqB n z (interior_subset hz), add_neg_cancel]
  apply TauCeti.exists_uniform_halfPlane_jets_of_gradient_bounds
    (J := fun n z y ↦ B n (z, y)) (η := 0) hR hΩ (by norm_num : (2 : ℝ≥0∞) < 3)
    (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hB (fun _ ↦ contDiff_const) hb
    (fun k L hL ↦ ⟨0, fun n i hi x hx ↦ by simp⟩)
    (fun n ↦ ?_) hw huR
    (fun n s hs v ↦ by
      rw [hBu n s ⟨hs, by simp⟩]
      exact hAR n s hs v)
    (fun Q hQS _ ↦ ⟨C, hC, fun n ↦ (hm n).mono_left hQS⟩) hgrad hK hKS
  filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter
    (isClosed_le continuous_const continuous_im).measurableSet)] with z hz
  exact ContinuousLinearMap.ext fun v ↦ hsqB n z hz v

end JainFirst.HigherConvergence
