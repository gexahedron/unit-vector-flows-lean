module

public import JainFirst.StripUniversalRegularity
public import JainFirst.Floer.V5.Native.IntrinsicPolygonHamiltonianDetection

/-! A completed polygon universal operator is onto once its actual coherent
intrinsic Hamiltonian tests are realized by the parameter derivative. -/

open Complex Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {S P B E H M : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {μ : Measure ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

set_option maxHeartbeats 1800000 in
/-- Intrinsic Hamiltonian detection works on the original weighted completion.
The cokernel hypothesis provides the actual continuous dual representative and
its continuation property, and the range is that of the same parameter family. -/
theorem surjective_polygonUniversal_of_intrinsicInteriorHamiltonians
    (A : S →L[ℝ] Lp B p μ) (C : P →L[ℝ] Lp B p μ)
    (hA : A.IsFredholm) (hσ : σ.IsNondegenerate) (u : ℂ → M)
    (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    {U : Set ℂ} (hU : IsOpen U) (hFinite : μ U < ⊤)
    (hMeasure : ∀ V ⊆ U, IsOpen V → V.Nonempty → 0 < μ V)
    (hCoker : ∀ ℓ : Lp B p μ →L[ℝ] ℝ, (∀ x, ℓ (A x) = 0) →
      ∃ η : ℂ → B →L[ℝ] ℝ, ContinuousOn η U ∧
        (∀ y : Lp B p μ, ℓ y = ∫ z, η z (y z) ∂μ) ∧
        ((∀ z ∈ U, η z = 0) → ℓ = 0))
    (hFrame : ∀ η : ℂ → B →L[ℝ] ℝ, ContinuousOn η U →
      ContinuousOn (fun z ↦ (⟨u z,(η z).comp (frame z).toContinuousLinearMap⟩ : CotangentBundle I M)) U)
    (hAction : ∀ H : ℂ → M → ℝ, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (uncurry H) →
      HasCompactSupport (uncurry H) → tsupport (uncurry H) ⊆ U ×ˢ (univ : Set M) →
      ∃ y : Lp B p μ, y =ᵐ[μ] (fun z ↦ -(frame z) (σ.hamiltonianVectorField (H z) (u z))) ∧
        y ∈ closure (range C)) :
    Surjective (A.coprod C) := by
  apply JainFirst.UREG.surjective_coprod_of_annihilator hA
  intro ℓ hℓA hℓC
  obtain ⟨η,hη,hrep,hUC⟩ := hCoker ℓ hℓA
  have hclosed : closure (range C) ⊆ {y | ℓ y = 0} :=
    closure_minimal (by rintro _ ⟨a,rfl⟩; exact hℓC a) (isClosed_eq ℓ.continuous continuous_const)
  let η' (z : ℂ) : TangentSpace I (u z) →L[ℝ] ℝ := (η z).comp (frame z).toContinuousLinearMap
  have hCot : ContinuousOn (fun z ↦ (⟨u z,η' z⟩ : CotangentBundle I M)) U := hFrame η hη
  have hZero (z : ℂ) (hz : z ∈ U) : η z = 0 := by
    by_contra hnz
    have hne : η' z ≠ 0 := by
      intro h
      apply hnz
      ext v
      obtain ⟨w,rfl⟩ := (frame z).surjective v
      exact DFunLike.congr_fun h w
    obtain ⟨H,hH,hComp,hSupp,_,hPos⟩ := exists_intrinsicPolygonHamiltonian_integral_pos
      hσ hU hz hFinite hMeasure hCot hne ((hU.prod isOpen_univ).mem_nhds ⟨hz,mem_univ (u z)⟩)
    obtain ⟨y,hy,hyC⟩ := hAction H hH hComp hSupp
    have hI : (∫ w, η w (y w) ∂μ) = 0 := (hrep y).symm.trans (hclosed hyC)
    rw [integral_congr_ae (hy.mono fun w hw ↦ by rw [hw,map_neg])] at hI
    rw [integral_neg,neg_eq_zero] at hI
    exact (ne_of_gt hPos) hI
  exact hUC hZero

end JainFirst.Floer.V5.Native

