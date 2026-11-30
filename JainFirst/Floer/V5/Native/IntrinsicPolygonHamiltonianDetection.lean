module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Manifold
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Intrinsic Hamiltonian detection for a continuous cotangent field defined
continuously on a physical open polygon window. -/

open Bundle Complex Filter Function MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  {u : ℂ → M} {η : ∀ z, TangentSpace I (u z) →L[ℝ] ℝ}
  {μ : Measure ℂ}

include hσ in
/-- A nonzero continuous cotangent field on an open window has a positive
integrable pairing with an actual compactly supported intrinsic Hamiltonian. -/
theorem exists_intrinsicPolygonHamiltonian_integral_pos
    {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz : z₀ ∈ U)
    (hFinite : μ U < ⊤) (hMeasure : ∀ V ⊆ U, IsOpen V → V.Nonempty → 0 < μ V)
    (hη : ContinuousOn (fun z ↦ (⟨u z,η z⟩ : CotangentBundle I M)) U)
    (hne : η z₀ ≠ 0) {W : Set (ℂ × M)} (hW : W ∈ 𝓝 (z₀,u z₀)) :
    ∃ K : ℂ → M → ℝ, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (uncurry K) ∧
      HasCompactSupport (uncurry K) ∧ tsupport (uncurry K) ⊆ W ∧
      Integrable (fun z ↦ η z (σ.hamiltonianVectorField (K z) (u z))) μ ∧
      0 < ∫ z, η z (σ.hamiltonianVectorField (K z) (u z)) ∂μ := by
  classical
  have hVec : ∃ v, η z₀ v ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨v,hv⟩ := hVec
  obtain ⟨H,hH,hCompact,hSupport,_,hX₀⟩ :=
    SmoothTwoForm.exists_contMDiff_hamiltonianVectorField_eq (J := 𝓘(ℝ,ℂ)) z₀ (u z₀)
      (hσ.isInvertible_flat _) ((η z₀ v) • v) hW
  let f (z : ℂ) := η z (σ.hamiltonianVectorField (H z) (u z))
  have hu : ContinuousOn u U :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).comp_continuousOn hη
  have hVector := (hσ.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp)
    (hH.of_le (by simp))).continuous.comp_continuousOn (continuousOn_id.prodMk hu)
  have hf : ContinuousOn f U :=
    continuous_snd.comp_continuousOn ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp_continuousOn
      (hη.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hVector))
  have hPos : 0 < f z₀ := by
    dsimp only [f]
    rw [hX₀,map_smul,smul_eq_mul]
    exact mul_self_pos.mpr hv
  have hN : U ∩ f ⁻¹' Ioi 0 ∈ 𝓝 z₀ :=
    inter_mem (hU.mem_nhds hz) ((hf.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds (Ioi_mem_nhds hPos))
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,ℂ)) z₀).mem_iff.1 hN
  let K (z : ℂ) : M → ℝ := b z • H z
  have hEq (z : ℂ) : η z (σ.hamiltonianVectorField (K z) (u z)) = b z * f z := by
    simp [K,f,SmoothTwoForm.hamiltonianVectorField_const_smul]
  have hSmooth : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (uncurry K) :=
    (b.contMDiff.comp contMDiff_fst).smul hH
  have hC : Continuous (fun z ↦ b z * f z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hZ : z ∈ U
    · exact b.contMDiff.continuous.continuousAt.mul (hf.continuousAt (hU.mem_nhds hZ))
    · have hOutside : z ∉ tsupport b := fun h ↦ hZ (hb h).1
      have hOpen : IsOpen (tsupport (b : ℂ → ℝ))ᶜ := isClosed_closure.isOpen_compl
      apply continuousAt_const.congr
      filter_upwards [hOpen.mem_nhds hOutside] with w hw
      have hB : b w = 0 := image_eq_zero_of_notMem_tsupport hw
      rw [hB,zero_mul]
  have hS : HasCompactSupport (fun z ↦ b z * f z) := b.hasCompactSupport.mul_right
  have hNonneg (z : ℂ) : 0 ≤ b z * f z := by
    by_cases hZ : z ∈ tsupport b
    · exact mul_nonneg b.nonneg (le_of_lt (hb hZ).2)
    · simp [image_eq_zero_of_notMem_tsupport hZ]
  have hBPos : b z₀ * f z₀ ≠ 0 := by simpa using ne_of_gt hPos
  have hBU : Function.support (fun z ↦ b z * f z) ⊆ U := by
    intro z hz
    have hB : b z ≠ 0 := fun h ↦ hz (by change b z * f z = 0; rw [h,zero_mul])
    exact (hb (subset_tsupport b (mem_support.2 hB))).1
  obtain ⟨C,hBound⟩ := hC.bounded_above_of_compact_support hS
  have hIntegrable := (integrableOn_iff_integrable_of_support_subset hBU).1
    (μ.integrableOn_of_bounded hFinite.ne hC.aestronglyMeasurable (Eventually.of_forall hBound))
  have hSupportPos : 0 < μ (Function.support (fun z ↦ b z * f z)) :=
    hMeasure _ hBU (isOpen_ne_fun hC continuous_const) ⟨z₀,hBPos⟩
  refine ⟨K,hSmooth,hCompact.smul_left,
    (tsupport_smul_subset_right (fun q : ℂ × M ↦ b q.1) (uncurry H)).trans hSupport,?_,?_⟩
  · simpa only [hEq] using hIntegrable
  · simpa only [hEq] using (integral_pos_iff_support_of_nonneg hNonneg hIntegrable).2 hSupportPos

end JainFirst.Floer.V5.Native

