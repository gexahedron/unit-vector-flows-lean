module

public import JainFirst.Floer.CompactFamilyTameBounds

/-! Ambient Hamiltonian vector fields tend uniformly to zero as a consequence
of the existing one-sided chart convergence, without scalar-factor hypotheses. -/

public noncomputable section

set_option autoImplicit false

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a compact target, convergence of the chart Hamiltonian vector fields to
zero is uniform after any fixed smooth ambient map. -/
theorem HalfChartDataConvergeWithin.eventually_ambient_hamiltonian_lt
    {form : SmoothTwoForm I M} {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) (⊤ : ℕ∞) ι)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)}
    (hdata : HalfChartDataConvergeWithin form J Ks Kt U)
    (hD : IsCompact D) (hDU : D ⊆ U) (hDH : D ⊆ upperHalf)
    (hzero : ∀ z ∈ D, ∀ x, Kt ∞ z x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ z ∈ D, ∀ x,
      ‖mvfderiv I ι x (form.hamiltonianVectorField (Kt p z) x)‖ < δ := by
  classical
  have hlocal (α : M) : ∃ V : Set M, IsOpen V ∧ α ∈ V ∧
      ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ z ∈ D, ∀ x ∈ V,
        ‖mvfderiv I ι x (form.hamiltonianVectorField (Kt p z) x)‖ < δ := by
    let e := extChartAt I α
    let T := trivializationAt E (TangentSpace I) α
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target α)
      (e α) (mem_extChartAt_target α)
    let K := closedBall (e α) (r / 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKe : K ⊆ e.target :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    let G : E → F := ι ∘ e.symm
    have hG : ContDiffOn ℝ (⊤ : ℕ∞) G e.target := by
      have h := hι.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := I) (n := (⊤ : ℕ∞)) α)
      exact contMDiffOn_iff_contDiffOn.1 h
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target α) (by simp)).mono hKe)
    let C := max 1 B
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsub : D ×ˢ K ⊆ (U ∩ upperHalf) ×ˢ (extChartAt I α).target :=
      fun q hq ↦ ⟨⟨hDU hq.1, hDH hq.1⟩, hKe hq.2⟩
    have hc := (hdata α).2.2.2.2.2 0 (by omega) (D ×ˢ K) hsub (hD.prod hK)
    have hz0 (z : ℝ × ℝ) (hz : z ∈ D) (y : E) :
        form.hamiltonianVectorFieldInChartAt α (Kt ∞) (z, y) = 0 := by
      rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
        show Kt ∞ z = (fun _ ↦ 0) from funext (hzero z hz),
        SmoothTwoForm.hamiltonianVectorField_const]
      exact map_zero _
    have hsmall : ∀ᶠ n : ℕ in atTop, ∀ q ∈ D ×ˢ K,
        ‖form.hamiltonianVectorFieldInChartAt α (Kt n) q‖ < δ / C := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc (δ / C) (div_pos hδ hC)] with n hn q hq
      have h := hn q hq
      rw [dist_iteratedFDerivWithin_zero, hz0 q.1 hq.1 q.2, dist_zero_left] at h
      exact h
    let V := e.source ∩ e ⁻¹' ball (e α) (r / 2)
    refine ⟨V, isOpen_extChartAt_preimage' α isOpen_ball,
      ⟨mem_extChartAt_source α, mem_ball_self (half_pos hr)⟩,
      eventually_nhds_infty_iff.mpr ⟨?_, ?_⟩⟩
    · intro z hz x _
      rw [show Kt ∞ z = (fun _ ↦ 0) from funext (hzero z hz),
        SmoothTwoForm.hamiltonianVectorField_const]
      change ‖mvfderiv I ι x (0 : TangentSpace I x)‖ < δ
      rw [map_zero, norm_zero]
      exact hδ
    · filter_upwards [hsmall] with n hn z hz x hx
      have hxe : x ∈ e.source := hx.1
      have hxK : e x ∈ K := ball_subset_closedBall hx.2
      let w := form.hamiltonianVectorFieldInChartAt α (Kt n) (z, e x)
      have hw : w = mfderiv I 𝓘(ℝ, E) e x (form.hamiltonianVectorField (Kt n z) x) := by
        rw [show w = form.hamiltonianVectorFieldInChartAt α (Kt n) (z, e x) from rfl,
          SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
        change T.continuousLinearMapAt ℝ (e.symm (e x))
          (form.hamiltonianVectorField (Kt n z) (e.symm (e x))) = _
        rw [show e.symm (e x) = x from e.left_inv hxe]
        exact congrArg (fun L : TangentSpace I x →L[ℝ] E ↦
          L (form.hamiltonianVectorField (Kt n z) x))
          (TangentBundle.continuousLinearMapAt_trivializationAt
            (I := I) (by simpa only [e, extChartAt_source] using hxe))
      have hGd : DifferentiableAt ℝ G (e x) :=
        (hG.contDiffAt ((isOpen_extChartAt_target α).mem_nhds (e.map_source hxe))).differentiableAt
          (by simp)
      have heq : G ∘ e =ᶠ[𝓝 x] ι := by
        filter_upwards [(isOpen_extChartAt_source (I := I) α).mem_nhds hxe] with y hy
        change ι (e.symm (e y)) = ι y
        rw [e.left_inv hy]
      have hd : mvfderiv I ι x (form.hamiltonianVectorField (Kt n z) x) = fderiv ℝ G (e x) w := by
        rw [hw, ← heq.mvfderiv_eq]
        exact mvfderiv_comp_apply_of_differentiableAt hGd
          (mdifferentiableAt_extChartAt (by simpa only [e, extChartAt_source] using hxe)) _
      calc
        _ = ‖fderiv ℝ G (e x) w‖ := congrArg norm hd
        _ ≤ C * ‖w‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hB _ hxK).trans (le_max_right _ _)) (norm_nonneg _))
        _ < C * (δ / C) := mul_lt_mul_of_pos_left (hn (z, e x) ⟨hz, hxK⟩) hC
        _ = δ := by field_simp
  choose V hV hαV hev using hlocal
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ ↦ mem_iUnion.2 ⟨x, hαV x⟩)
  have hall : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ α ∈ S, ∀ z ∈ D, ∀ x ∈ V α,
      ‖mvfderiv I ι x (form.hamiltonianVectorField (Kt p z) x)‖ < δ :=
    (Finset.eventually_all S).2 (fun α _ ↦ hev α)
  filter_upwards [hall] with p hp z hz x
  obtain ⟨α, hα, hx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
  exact hp α hα z hz x hx

end JainFirst.Unconditional.Extraction.SmallEnergy
