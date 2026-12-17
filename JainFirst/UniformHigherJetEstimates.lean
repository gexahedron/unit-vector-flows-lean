module

public import JainFirst.UniformHigherJetHalfNonlinear
public import JainFirst.UniformHigherJetMorrey
import JainFirst.CompactnessG3bBootstrap
import JainFirst.BoundaryBootstrap
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all JainFirst.UniformHigherJetNonlinear

/-!
# Uniform higher jets for nonlinear planar Cauchy–Riemann equations

Uniform compact image and initial weak-gradient bounds, with smooth data bounded
in every order, imply uniform pointwise jets on each fixed compact source window.
The half-plane theorem includes the real edge. Its source window is chosen before
the derivative order; intermediate windows and constants may depend on that order.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V}

/-- Compact classical gradient bounds on an upper-half window provide uniform
`Lᵖ` bounds for its weak derivatives, including the trace edge. -/
theorem exists_weak_gradient_bounds_halfPlane_of_classical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p : ℝ≥0∞} {u : ℕ → ℂ → F}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hC : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ C : ℝ, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ C)
    (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ)))
    (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ B : ℝ≥0, ∀ n, ∃ D,
      HasWeakFDerivOn volume (Opens.interior ((W : Set ℂ) ∩ {z | 0 ≤ z.im})) (u n) D ∧
        eLpNorm D p (volume.restrict ((W : Set ℂ) ∩ {z | 0 ≤ z.im})) ≤ B := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hsub : (W : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆
      (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter_left _ (subset_closure.trans hWΩ)
  have huniq : UniqueDiffOn ℝ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    simpa only [inter_comm] using (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  obtain ⟨C, hC⟩ := hC _ (inter_subset_inter_left _ hWΩ)
    (hWc.inter_right (isClosed_le continuous_const continuous_im))
  obtain ⟨B, hB⟩ := exists_eLpNorm_le_of_ae_norm_le (E := ℂ →L[ℝ] F) (p := p)
    ((measure_mono inter_subset_left).trans_lt
      ((measure_mono subset_closure).trans_lt hWc.measure_lt_top)).ne C
  refine ⟨B, fun n => ⟨fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), ?_, ?_⟩⟩
  · have hlow : Opens.interior ((W : Set ℂ) ∩ {z | 0 ≤ z.im}) ≤ Ω.upperHalf := by
      rw [Opens.interior_inter_setOf_im_nonneg_eq_upperHalf]
      exact Opens.upperHalf_mono (subset_closure.trans hWΩ)
    refine (((hu n).mono Ω.coe_upperHalf_subset).hasWeakFDerivOn_fderiv.mono hlow).congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem
      (Opens.interior ((W : Set ℂ) ∩ {z | 0 ≤ z.im})).isOpen.measurableSet] with z hz
    obtain ⟨hzΩ, hzim⟩ := Opens.mem_upperHalf.1 (hlow hz)
    have hH : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 z :=
      mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hzim)
        fun _ hy => hy.le
    exact (fderivWithin_of_mem_nhds (inter_mem (Ω.isOpen.mem_nhds hzΩ) hH)).symm
  · apply hB
    · exact (((hu n).continuousOn_fderivWithin huniq le_rfl).mono hsub).aestronglyMeasurable
        (W.isOpen.measurableSet.inter (measurableSet_le measurable_const measurable_im))
    · exact (ae_restrict_mem (W.isOpen.measurableSet.inter
        (measurableSet_le measurable_const measurable_im))).mono
          fun z hz => hC n z ⟨subset_closure hz.1, hz.2⟩

/-- Smooth nonlinear Cauchy–Riemann solutions with a totally real boundary have
uniform canonical within jets on each fixed compact upper-half window. The only
solution bounds assumed are the compact image bound and initial weak-gradient bound. -/
theorem exists_bound_iteratedFDerivWithin_of_isWeakCauchyRiemannOn_halfPlane
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ∞ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ∞ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ k : ℕ, ∀ L : Set (ℂ × V), IsCompact L →
      ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ x ∈ L,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ k : ℕ, ∀ L : Set (ℂ × V), IsCompact L →
      ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ x ∈ L,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v,
      R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, ∃ D,
        HasWeakFDerivOn volume (Opens.interior ((W : Set ℂ) ∩ {z | 0 ≤ z.im})) (u n) D ∧
          eLpNorm D p (volume.restrict ((W : Set ℂ) ∩ {z | 0 ≤ z.im})) ≤ B)
    {K : Set ℂ} (hKc : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∀ k : ℕ, ∃ B : ℝ, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B := by
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure
    hKc (hKΩ.trans inter_subset_left)
  have hWK : K ⊆ (W : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    fun z hz => ⟨hKW hz, (hKΩ hz).2⟩
  intro k
  obtain ⟨B, hB⟩ := exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane
    hR hΩ hp hp' (ℓ := k + 1)
    (fun n => (hJ n).of_le (by simp)) (fun n => (hη n).of_le (by simp))
    (hBJ (k + 1)) (hBη (k + 1)) hJ2 hu huR hJR hK hd hWc hWΩ
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDerivWithin_of_eLpNormWkp_le_halfPlane
    (F := V) hp k hKc hWK B
  refine ⟨C, fun n z hz => ?_⟩
  have hb := hC (u n) ((hu n).continuousOn.mono
    (inter_subset_inter_left _ (subset_closure.trans hWΩ))) (hB n) z hz
  have hs : ((W : Set ℂ) ∩ {z | 0 ≤ z.im}) =ᶠ[𝓝 z]
      ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    filter_upwards [W.isOpen.mem_nhds (hKW hz)] with y hy
    exact ⟨fun h => ⟨hWΩ (subset_closure h.1), h.2⟩, fun h => ⟨hy, h.2⟩⟩
  rwa [iteratedFDerivWithin_congr_set hs k] at hb

/-- Uniform higher jets up to the real edge from classical compact gradient bounds.
Qualitative boundary regularity supplies the classical first derivatives; the
initial weak-gradient estimates are then derived, before the quantitative induction. -/
theorem exists_uniform_halfPlane_jets_of_gradient_bounds
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ∞ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ∞ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ k : ℕ, ∀ L : Set (ℂ × V), IsCompact L →
      ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ x ∈ L,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ k : ℕ, ∀ L : Set (ℂ × V), IsCompact L →
      ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ x ∈ L,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v,
      R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hC : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ C : ℝ, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ C)
    {K : Set ℂ} (hKc : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∀ k : ℕ, ∃ B : ℝ, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B := by
  apply exists_bound_iteratedFDerivWithin_of_isWeakCauchyRiemannOn_halfPlane
    hR hΩ hp hp' hJ hη hBJ hBη hJ2 hu huR hJR hK
    (exists_weak_gradient_bounds_halfPlane_of_classical (fun n => ?_) hC) hKc hKΩ
  exact contDiffOn_of_isWeakCauchyRiemannOn_halfPlane hp isOpen_univ
    ((hJ n).of_le (by simp)).contDiffOn ((hη n).of_le (by simp)).contDiffOn
    (fun _ _ => mem_univ _) (hJ2 n) hR (huR n) (hJR n) (hu n)

end TauCeti
