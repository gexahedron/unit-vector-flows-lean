module

public import JainFirst.Unconditional.CrossBlock.Energy.FactorWinding
public import JainFirst.Native.StripAnalysis.StripComplexModelChange

/-!
# Slices of product complex coordinates

For a product `M₁ × M₂` of complex manifolds with product charts, the tangent coordinate change is block diagonal
(`TauCeti.Manifold.tangentCoordChange_prod`), so its determinant is the product of the factor determinants
(`det_tangentCoordChange_prodSelf`). Along a slice, where one factor is frozen, the frozen block is the identity.
Hence the squared determinant line of the product, read along a slice, has the same preferred transitions as the
squared determinant line of the moving factor (`lineCoreAlong_sliceRight`, `lineCoreAlong_sliceLeft`,
`lineCoreAlong_sliceNested`). Finally Maslov phases are unchanged by a complex-linear change of model
(`maslovPhase_map_modelEquiv`).
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold ComplexConjugate

namespace JainFirst.Unconditional.CrossBlock

open JainFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

/-! ### Tangent coordinate changes of products -/

section Product

variable {E₁ E₂ M₁ M₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) 1 M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) 1 M₂]

/-- Product charts read in the untagged product model. -/
@[reducible] def prodSelfChartedSpace : ChartedSpace (E₁ × E₂) (M₁ × M₂) :=
  prodChartedSpace E₁ M₁ E₂ M₂

attribute [local instance] prodSelfChartedSpace

theorem prodSelf_isManifold : IsManifold 𝓘(ℂ, E₁ × E₂) 1 (M₁ × M₂) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ, E₁)) (I' := 𝓘(ℂ, E₂)) M₁ M₂

attribute [local instance] prodSelf_isManifold

/-- Changing the model by an equality of models does not change the tangent coordinate change. -/
theorem tangentCoordChange_congr_model {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I₁ I₂ : ModelWithCorners ℂ E H} (h : I₁ = I₂) [IsManifold I₁ 1 M] [IsManifold I₂ 1 M]
    (x y z : M) : tangentCoordChange I₁ x y z = tangentCoordChange I₂ x y z := by
  subst h
  rfl

/-- The determinant of a product tangent coordinate change is the product of the factor determinants. -/
theorem det_tangentCoordChange_prodSelf {p q z : M₁ × M₂}
    (h₁ : z.1 ∈ (chartAt E₁ p.1).source ∩ (chartAt E₁ q.1).source)
    (h₂ : z.2 ∈ (chartAt E₂ p.2).source ∩ (chartAt E₂ q.2).source) :
    (tangentCoordChange 𝓘(ℂ, E₁ × E₂) p q z).det =
      (tangentCoordChange 𝓘(ℂ, E₁) p.1 q.1 z.1).det * (tangentCoordChange 𝓘(ℂ, E₂) p.2 q.2 z.2).det := by
  have hI : (𝓘(ℂ, E₁ × E₂) : ModelWithCorners ℂ (E₁ × E₂) (E₁ × E₂)) = 𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂) :=
    modelWithCornersSelf_prod
  have : IsManifold (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂) : ModelWithCorners ℂ (E₁ × E₂) (E₁ × E₂)) 1 (M₁ × M₂) :=
    IsManifold.prod (I := 𝓘(ℂ, E₁)) (I' := 𝓘(ℂ, E₂)) M₁ M₂
  rw [tangentCoordChange_congr_model hI]
  have hz : z ∈ (extChartAt (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) p).source ∩
      (extChartAt (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) q).source := by
    simp only [extChartAt_prod, PartialEquiv.prod_source, mem_inter_iff, mem_prod, extChartAt_source]
    exact ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
  have hp := TauCeti.Manifold.tangentCoordChange_prod (I := 𝓘(ℂ, E₁)) (J := 𝓘(ℂ, E₂)) hz
  have hd : (tangentCoordChange (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) p q z).det =
      ((tangentCoordChange 𝓘(ℂ, E₁) p.1 q.1 z.1).prodMap
        (tangentCoordChange 𝓘(ℂ, E₂) p.2 q.2 z.2)).det :=
    congrArg ContinuousLinearMap.det hp
  refine hd.trans ?_
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]

end Product

/-- A tangent coordinate change from a chart to itself has determinant one. -/
theorem det_tangentCoordChange_self {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] {x z : M}
    (hz : z ∈ (chartAt E x).source) : (tangentCoordChange 𝓘(ℂ, E) x x z).det = 1 := by
  have h : tangentCoordChange 𝓘(ℂ, E) x x z = ContinuousLinearMap.id ℂ E :=
    ContinuousLinearMap.ext fun v ↦ tangentCoordChange_self (by rwa [extChartAt_source])
  rw [h, ContinuousLinearMap.det_id]

/-! ### Slices -/

section Slices

variable {E₁ E₂ M₁ M₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) 1 M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) 1 M₂]
  {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

attribute [local instance] prodSelfChartedSpace prodSelf_isManifold

theorem eventually_mem_chart_source {E M : Type} [TopologicalSpace E] [TopologicalSpace M]
    [ChartedSpace E M] (e : C(X', M)) (b₀ : X') :
    ∀ᶠ b in 𝓝 b₀, e b ∈ (chartAt E (e b₀)).source :=
  e.continuous.continuousAt.eventually
    ((chartAt E (e b₀)).open_source.mem_nhds (mem_chart_source E _))

/-- **Slice with the second factor frozen.** -/
theorem lineCoreAlong_sliceRight (E : C(X, M₁ × M₂)) (e₁ : C(X', M₁)) (g : C(X', X)) (y₂ : M₂)
    (hE : ∀ x, E (g x) = (e₁ x, y₂)) :
    LineCoreAlong (coordDetCore (F := E₁ × E₂) E) (coordDetCore (F := E₁) e₁) g := by
  apply lineCoreAlong_coordDetCore
  intro b₀
  filter_upwards [eventually_mem_chart_source (E := E₁) e₁ b₀] with b hb
  rw [hE, hE, det_tangentCoordChange_prodSelf (p := (e₁ b, y₂)) (q := (e₁ b₀, y₂)) (z := (e₁ b, y₂))
    ⟨mem_chart_source _ _, hb⟩ ⟨mem_chart_source _ _, mem_chart_source _ _⟩,
    det_tangentCoordChange_self (mem_chart_source _ _), mul_one]

/-- **Slice with the first factor frozen.** -/
theorem lineCoreAlong_sliceLeft (E : C(X, M₁ × M₂)) (e₂ : C(X', M₂)) (g : C(X', X)) (y₁ : M₁)
    (hE : ∀ x, E (g x) = (y₁, e₂ x)) :
    LineCoreAlong (coordDetCore (F := E₁ × E₂) E) (coordDetCore (F := E₂) e₂) g := by
  apply lineCoreAlong_coordDetCore
  intro b₀
  filter_upwards [eventually_mem_chart_source (E := E₂) e₂ b₀] with b hb
  rw [hE, hE, det_tangentCoordChange_prodSelf (p := (y₁, e₂ b)) (q := (y₁, e₂ b₀)) (z := (y₁, e₂ b))
    ⟨mem_chart_source _ _, mem_chart_source _ _⟩ ⟨mem_chart_source _ _, hb⟩,
    det_tangentCoordChange_self (mem_chart_source _ _), one_mul]

/-- **Nested slice**: a frozen first factor `w` inside the first factor of the product. -/
theorem lineCoreAlong_sliceNested {EW W : Type} [NormedAddCommGroup EW] [NormedSpace ℂ EW]
    [FiniteDimensional ℂ EW] [TopologicalSpace W] [ChartedSpace EW W] [IsManifold 𝓘(ℂ, EW) 1 W] (w : W)
    (E : C(X, (W × M₁) × M₂)) (e : C(X', M₁ × M₂)) (g : C(X', X))
    (hE : ∀ x, E (g x) = ((w, (e x).1), (e x).2)) :
    LineCoreAlong (coordDetCore (F := (EW × E₁) × E₂) E) (coordDetCore (F := E₁ × E₂) e) g := by
  apply lineCoreAlong_coordDetCore
  intro b₀
  filter_upwards [eventually_mem_chart_source (E := E₁ × E₂) e b₀] with b hb
  have hb' : (e b).1 ∈ (chartAt E₁ (e b₀).1).source ∧ (e b).2 ∈ (chartAt E₂ (e b₀).2).source := hb
  rw [hE, hE, det_tangentCoordChange_prodSelf (p := ((w, (e b).1), (e b).2))
      (q := ((w, (e b₀).1), (e b₀).2)) (z := ((w, (e b).1), (e b).2))
      ⟨mem_chart_source _ _, (show (w, (e b).1) ∈ (chartAt (EW × E₁) (w, (e b₀).1)).source from
        ⟨mem_chart_source _ _, hb'.1⟩)⟩
      ⟨mem_chart_source _ _, hb'.2⟩,
    det_tangentCoordChange_prodSelf (p := (w, (e b).1)) (q := (w, (e b₀).1)) (z := (w, (e b).1))
      ⟨mem_chart_source _ _, mem_chart_source _ _⟩ ⟨mem_chart_source _ _, hb'.1⟩,
    det_tangentCoordChange_self (mem_chart_source _ _), one_mul,
    det_tangentCoordChange_prodSelf (p := e b) (q := e b₀) (z := e b)
      ⟨mem_chart_source _ _, hb'.1⟩ ⟨mem_chart_source _ _, hb'.2⟩]

end Slices

/-! ### Maslov phases under a change of complex model -/

section Phase

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- A complex-linear equivalence of models does not change Maslov phases. -/
theorem maslovPhase_map_modelEquiv (a : V ≃L[ℂ] W) {A B : Submodule ℝ V}
    (hA : IsComplexRealForm A) (hB : IsComplexRealForm B) :
    (JainFirst.Native.StripAnalysis.isComplexRealForm_map_modelEquiv a hA).maslovPhase
        (JainFirst.Native.StripAnalysis.isComplexRealForm_map_modelEquiv a hB) =
      hA.maslovPhase hB := by
  obtain ⟨T, hT⟩ := hA.exists_linearEquiv_map_eq hB
  let aL : V ≃ₗ[ℂ] W := a.toLinearEquiv
  let T' : W ≃ₗ[ℂ] W := (aL.symm.trans T).trans aL
  have haA := JainFirst.Native.StripAnalysis.isComplexRealForm_map_modelEquiv a hA
  have hT' : (A.map (aL.toLinearMap.restrictScalars ℝ)).map ((T' : W →ₗ[ℂ] W).restrictScalars ℝ) =
      B.map (aL.toLinearMap.restrictScalars ℝ) := by
    rw [← hT, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro v
    simp [T', aL]
  rw [haA.maslovPhase_congr _ (haA.map_linearEquiv T') hT'.symm, haA.maslovPhase_map,
    hA.maslovPhase_congr hB (hA.map_linearEquiv T) hT.symm, hA.maslovPhase_map]
  have hdet : LinearMap.det (T' : W →ₗ[ℂ] W) = LinearMap.det (T : V →ₗ[ℂ] V) := by
    change LinearMap.det ((aL : V →ₗ[ℂ] W) ∘ₗ (T : V →ₗ[ℂ] V) ∘ₗ (aL.symm : W →ₗ[ℂ] V)) = _
    exact LinearMap.det_conj _ _
  rw [hdet]

end Phase

end JainFirst.Unconditional.CrossBlock
