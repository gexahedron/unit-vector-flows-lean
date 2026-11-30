module

public import JainFirst.StripNativeSectionModel
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.Cayley.Basic

/-!
# Native compatible parameter directions on a vector bundle

The compatible Cayley equations define a closed subspace of actual `Cᵏ`
endomorphism sections, including on a nontrivial bundle. The prescribed zero
set is exact. Finite native chart-frame norms make this space Banach and second
countable. The construction applies to tangent bundles and to pullback bundles
over a time-parameter base; it does not select the geometric strip charts or
assert a norm-smooth nonlinear native Cayley chart.
-/

public noncomputable section

open Bundle Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {k : ℕ}
  (σ : ∀ x, SymplecticForm (V x)) (J : ∀ x, AlmostComplexStructure (V x))

local notation "W" => fun x : M ↦ V x →L[ℝ] V x
local notation "G" => F →L[ℝ] F

private def nativeForgetEnd (x : M) : (V x →L[ℝ] V x) →ₗ[ℝ] Module.End ℝ (V x) where
  toFun C := C.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def nativeCayleyFiber (x : M) : Submodule ℝ (V x →L[ℝ] V x) :=
  ((J x).tangentSpace ⊓ ((σ x).associatedBilinForm (J x)).selfAdjointSubmodule).comap
    (nativeForgetEnd x)

/-- The global native `Cᵏ` compatible Cayley directions on `End(V)`, with exact
vanishing on the prescribed subset of the parameter base. -/
def nativeCayleySectionDirections (S : Set M) : Submodule ℝ Cₛ^k⟮I; G, W⟯ :=
  nativeSectionDirections (nativeCayleyFiber σ J) S

omit [∀ x, FiniteDimensional ℝ (V x)] in
/-- Native compatible coordinates satisfy precisely the fibre Cayley linear
equations and the stated boundary values. -/
@[simp]
theorem mem_nativeCayleySectionDirections (S : Set M) (C : Cₛ^k⟮I; G, W⟯) :
    C ∈ nativeCayleySectionDirections σ J S ↔
      (∀ x, (C x).toLinearMap ∈ (J x).tangentSpace ∧
        (C x).toLinearMap ∈ ((σ x).associatedBilinForm (J x)).selfAdjointSubmodule) ∧
      ∀ x ∈ S, C x = 0 := by
  rw [nativeCayleySectionDirections, mem_nativeSectionDirections]
  rfl

variable [ContMDiffVectorBundle k F V I] [IsManifold I k M]
  {ι : Type*} (e : ι → Trivialization (F →L[ℝ] F)
    (π (F →L[ℝ] F) (fun x : M ↦ V x →L[ℝ] V x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- The native compatible linear constraints are closed. Closedness is derived
from the finite-dimensional fibres, without an extra fibre-closedness premise. -/
theorem isClosed_nativeCayleySectionDirections (hcover : ∀ x, ∃ i, x ∈ U i) (S : Set M) :
    letI := ContMDiffSection.frameTopology (I := I) (n := k) e U hU
    IsClosed (nativeCayleySectionDirections (I := I) (F := F) (k := k) σ J S :
      Set Cₛ^k⟮I; G, W⟯) :=
  isClosed_nativeSectionDirections e U hU hcover (nativeCayleyFiber σ J)
    (fun x ↦ (nativeCayleyFiber σ J x).isClosed_of_finiteDimensional) S

section FiniteAtlas

variable [Fintype ι] {c : ∀ i, U i}
  {K : ∀ i, Compacts (extChartAt I (c i)).target}
  (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

/-- The actual global compatible parameter directions form a Banach space in
the native finite-atlas norm. -/
theorem completeSpace_nativeCayleySectionDirections [LocallyCompactSpace E] [CompleteSpace F]
    (S : Set M) :
    letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
    CompleteSpace (nativeCayleySectionDirections (I := I) (F := F) (k := k) σ J S) :=
  completeSpace_nativeSectionDirections e U hU hK (nativeCayleyFiber σ J)
    (fun x ↦ (nativeCayleyFiber σ J x).isClosed_of_finiteDimensional) S

omit [∀ x, FiniteDimensional ℝ (V x)] in
/-- The native compatible parameter directions are second countable when the
model fibre and the finitely many frame domains satisfy the usual countability
conditions. No support restriction on the whole section is imposed. -/
theorem secondCountable_nativeCayleySectionDirections [LocallyCompactSpace E]
    [SecondCountableTopology G] [∀ i, SigmaCompactSpace (U i)] (S : Set M) :
    letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
    SecondCountableTopology
      (nativeCayleySectionDirections (I := I) (F := F) (k := k) σ J S) :=
  secondCountable_nativeSectionDirections e U hU hK (nativeCayleyFiber σ J) S

end FiniteAtlas

end JainFirst.UREG
