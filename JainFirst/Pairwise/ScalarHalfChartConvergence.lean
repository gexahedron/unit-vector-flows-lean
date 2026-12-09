module

public import JainFirst.Pairwise.ScalarCompactConvergence
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts

/-! A fixed almost-complex structure and scalar multiples of fixed smooth
Hamiltonians satisfy the complete one-sided chart convergence condition. -/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The actual Hamiltonian vector field in every chart is linear under a
constant scalar multiplication of its Hamiltonian. -/
theorem hamiltonianVectorFieldInChartAt_scalar (ω : SmoothTwoForm I M)
    (α : M) (K : ℝ × ℝ → M → ℝ) (c : ℝ) :
    ω.hamiltonianVectorFieldInChartAt α (c • K) =
      c • ω.hamiltonianVectorFieldInChartAt α K := by
  funext p
  rcases p with ⟨z,y⟩
  change ω.hamiltonianVectorFieldInChartAt α (c • K) (z,y) =
    c • ω.hamiltonianVectorFieldInChartAt α K (z,y)
  rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
    SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
  rw [show (c • K) z = c • K z from rfl,
    SmoothTwoForm.hamiltonianVectorField_const_smul,map_smul]

/-- Scalar convergence alone proves all six clauses of the one-sided chart
condition, including compact-uniform convergence of the derivatives through
orders two and three. -/
theorem halfChartDataConvergeWithin_scalar {ω : SmoothTwoForm I M}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : ℝ × ℝ → M → ℝ} {c : OnePoint ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ ↦ c n) atTop (𝓝 (c ∞)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α : M, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α : M, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target)) :
    HalfChartDataConvergeWithin ω (fun _ ↦ J) (fun p ↦ c p • Ks)
      (fun p ↦ c p • Kt) U := by
  intro α
  have hsub : (U ∩ upperHalf) ×ˢ (extChartAt I α).target ⊆
      univ ×ˢ (extChartAt I α).target := prod_mono (subset_univ _) subset_rfl
  have hs : UniqueDiffOn ℝ ((U ∩ upperHalf) ×ˢ (extChartAt I α).target) :=
    uniqueDiffOn_halfWindow hU (isOpen_extChartAt_target α)
  simp only [hamiltonianVectorFieldInChartAt_scalar]
  refine ⟨fun _ ↦ (hJ α).mono hsub,
    fun p ↦ ((hXs α).mono hsub).const_smul (c p),
    fun p ↦ ((hXt α).mono hsub).const_smul (c p),
    fun _ _ K _ _ ↦ tendstoUniformlyOn_const_self _ _ K, ?_, ?_⟩
  · intro k hk K hK hKc
    exact JainFirst.Pairwise.tendstoUniformlyOn_iteratedFDerivWithin_scalar
      hc hs hk ((hXs α).mono hsub) hK hKc
  · intro k hk K hK hKc
    exact JainFirst.Pairwise.tendstoUniformlyOn_iteratedFDerivWithin_scalar
      hc hs hk ((hXt α).mono hsub) hK hKc

end JainFirst.Unconditional.Extraction.SmallEnergy
