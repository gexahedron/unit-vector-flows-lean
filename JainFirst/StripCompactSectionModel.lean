module

public import JainFirst.StripNativeCompatibleDirections
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
import all JainFirst.StripNativeSectionModel
import all TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
import all TauCeti.Geometry.Manifold.VectorBundle.Section.Topology

/-!
# Global parameter norms on a compact base

Compactness supplies the finite chart-frame data used by the native section
norm. The resulting norm has the native compact derivative topology, and the
closed boundary-fixed parameter subspaces are complete and second countable.
The base may have boundary or corners. No finite atlas, support bound, or
countability assumption on the collection of sections is an application input.

The final two results specialize to the actual compatible Cayley directions
on an endomorphism bundle. Identification with nonlinear compatible fields and
the geometric weighted strip charts remain separate.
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
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] {k : ℕ}

/-- The open base of the preferred bundle frame at a point. -/
@[expose]
def compactFrameDomain (x : M) : Opens M :=
  ⟨(trivializationAt F V x).baseSet, (trivializationAt F V x).open_baseSet⟩

variable [ContMDiffVectorBundle k F V I] [IsManifold I k M]

/-- The canonical native topology uses all preferred bundle frames. -/
@[expose, instance_reducible]
def compactSectionTopology : TopologicalSpace Cₛ^k⟮I; F, V⟯ :=
  ContMDiffSection.frameTopology (fun x ↦ trivializationAt F V x)
    (compactFrameDomain (F := F) (V := V)) (fun _ ↦ Subset.rfl)

variable [CompactSpace M] [LocallyCompactSpace E]

/-- Compactness supplies actual finite chart-frame data whose compact coordinate
pieces cover the base by their relative interiors. -/
@[expose]
def compactSectionAtlas :
    Σ (N : ℕ) (r : Fin N → M) (c : ∀ i, compactFrameDomain (F := F) (V := V) (r i)),
      {K : ∀ i, Compacts (extChartAt I (c i)).target //
        ∀ y : M, ∃ i, ∃ hyU : y ∈ compactFrameDomain (F := F) (V := V) (r i),
          ∃ hy : (⟨y, hyU⟩ : compactFrameDomain (F := F) (V := V) (r i)) ∈
            (extChartAt I (c i)).source,
          (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
            (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target)} :=
    Classical.choice <| by
  let _ := I.locallyCompactSpace
  obtain ⟨N, r, c, K, hK⟩ := exists_finite_compact_chart_cover_of_opens_cover
    (I := I) (compactFrameDomain (F := F) (V := V))
    (fun y ↦ ⟨y, mem_baseSet_trivializationAt F V y⟩)
  exact ⟨⟨N, r, c, K, hK⟩⟩

private abbrev compactFrames :=
  fun i : Fin (compactSectionAtlas (I := I) (F := F) (V := V)).1 ↦
    trivializationAt F V ((compactSectionAtlas (I := I) (F := F) (V := V)).2.1 i)

private abbrev compactDomains :=
  fun i : Fin (compactSectionAtlas (I := I) (F := F) (V := V)).1 ↦
    compactFrameDomain (F := F) (V := V)
      ((compactSectionAtlas (I := I) (F := F) (V := V)).2.1 i)

/-- A global native `Cᵏ` section norm chosen from compactness of the base.
Its addition is the original pointwise addition of sections. -/
@[expose, instance_reducible]
def compactSectionNormedAddCommGroup : NormedAddCommGroup Cₛ^k⟮I; F, V⟯ :=
  nativeSectionNormedAddCommGroup (k := k)
    (fun i ↦ trivializationAt F V
      ((compactSectionAtlas (I := I) (F := F) (V := V)).2.1 i))
    (fun i ↦ compactFrameDomain (F := F) (V := V)
      ((compactSectionAtlas (I := I) (F := F) (V := V)).2.1 i))
    (fun _ ↦ Subset.rfl) (compactSectionAtlas (I := I) (F := F) (V := V)).2.2.2.property

/-- The compact-base native norm is compatible with real scalar multiplication. -/
@[expose, instance_reducible]
def compactSectionNormedSpace :
    letI := compactSectionNormedAddCommGroup (I := I) (F := F) (V := V) (k := k)
    NormedSpace ℝ Cₛ^k⟮I; F, V⟯ :=
  nativeSectionNormedSpace (k := k)
    (fun i ↦ trivializationAt F V
      ((compactSectionAtlas (I := I) (F := F) (V := V)).2.1 i))
    (fun i ↦ compactFrameDomain (F := F) (V := V)
      ((compactSectionAtlas (I := I) (F := F) (V := V)).2.1 i))
    (fun _ ↦ Subset.rfl) (compactSectionAtlas (I := I) (F := F) (V := V)).2.2.2.property

/-- The compact-base norm induces the native compact derivative topology. -/
theorem topologicalSpace_compactSectionNormedAddCommGroup :
    letI := compactSectionNormedAddCommGroup (I := I) (F := F) (V := V) (k := k)
    (inferInstance : TopologicalSpace Cₛ^k⟮I; F, V⟯) =
      compactSectionTopology (I := I) (F := F) (V := V) (k := k) := by
  change ContMDiffSection.frameTopology (I := I) (n := k)
    (compactFrames (I := I) (F := F) (V := V)) (compactDomains (I := I) (F := F) (V := V))
    (fun _ ↦ Subset.rfl) = _
  exact ContMDiffSection.frameTopology_eq_of_covers (I := I) (n := k) _ _ _
    (cover_of_extChartAt_cover (compactSectionAtlas (I := I) (F := F) (V := V)).2.2.2.property)
    _ _ _ (fun y ↦ ⟨y, mem_baseSet_trivializationAt F V y⟩)

/-- All closed pointwise linear equations and exact prescribed zero values give
a Banach parameter carrier on a compact base. No chart cover is supplied. -/
theorem completeSpace_compactSectionDirections [CompleteSpace F]
    (L : ∀ x, Submodule ℝ (V x)) (hL : ∀ x, IsClosed (L x : Set (V x))) (S : Set M) :
    letI := compactSectionNormedAddCommGroup (I := I) (F := F) (V := V) (k := k)
    CompleteSpace (nativeSectionDirections (I := I) (F := F) (k := k) L S) :=
  completeSpace_nativeSectionDirections (k := k)
    (compactFrames (I := I) (F := F) (V := V)) (compactDomains (I := I) (F := F) (V := V))
    (fun _ ↦ Subset.rfl) (compactSectionAtlas (I := I) (F := F) (V := V)).2.2.2.property L hL S

/-- The compact-base native parameter carrier is second countable on a
finite-dimensional manifold, with second-countable model fibre. -/
theorem secondCountable_compactSectionDirections [FiniteDimensional ℝ E]
    [SecondCountableTopology F] (L : ∀ x, Submodule ℝ (V x)) (S : Set M) :
    letI := compactSectionNormedAddCommGroup (I := I) (F := F) (V := V) (k := k)
    SecondCountableTopology (nativeSectionDirections (I := I) (F := F) (k := k) L S) := by
  let _ := I.locallyCompactSpace
  let _ := I.secondCountableTopology
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : ∀ i, SigmaCompactSpace (compactDomains (I := I) (F := F) (V := V) i) := fun i ↦ by
    let _ := (compactDomains (I := I) (F := F) (V := V) i).isOpen.locallyCompactSpace
    infer_instance
  exact secondCountable_nativeSectionDirections (k := k)
    (compactFrames (I := I) (F := F) (V := V)) (compactDomains (I := I) (F := F) (V := V))
    (fun _ ↦ Subset.rfl) (compactSectionAtlas (I := I) (F := F) (V := V)).2.2.2.property L S

section Compatible

variable [FiniteDimensional ℝ F]
  (σ : ∀ x, SymplecticForm (V x)) (J : ∀ x, AlmostComplexStructure (V x))

/-- Global compatible boundary-fixed Cayley directions form a Banach space on
a compact finite-rank bundle. The norm is obtained from compactness itself. -/
theorem completeSpace_compactCayleySectionDirections (S : Set M) :
    letI := compactSectionNormedAddCommGroup (I := I) (k := k)
      (F := F →L[ℝ] F) (V := fun x ↦ V x →L[ℝ] V x)
    CompleteSpace (nativeCayleySectionDirections (I := I) (F := F) (k := k) σ J S) := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x ↦ VectorBundle.finiteDimensional ℝ F V x
  exact completeSpace_nativeCayleySectionDirections (k := k) σ J
    (compactFrames (I := I) (F := F →L[ℝ] F) (V := fun x ↦ V x →L[ℝ] V x))
    (compactDomains (I := I) (F := F →L[ℝ] F) (V := fun x ↦ V x →L[ℝ] V x))
    (fun _ ↦ Subset.rfl)
    (compactSectionAtlas (I := I) (F := F →L[ℝ] F)
      (V := fun x ↦ V x →L[ℝ] V x)).2.2.2.property S

/-- The same global compatible parameter model is second countable. Boundary
values are imposed on an arbitrary subset, and no fixed support is required. -/
theorem secondCountable_compactCayleySectionDirections [FiniteDimensional ℝ E] (S : Set M) :
    letI := compactSectionNormedAddCommGroup (I := I) (k := k)
      (F := F →L[ℝ] F) (V := fun x ↦ V x →L[ℝ] V x)
    SecondCountableTopology
      (nativeCayleySectionDirections (I := I) (F := F) (k := k) σ J S) := by
  let _ := I.locallyCompactSpace
  let _ := I.secondCountableTopology
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : ∀ i, SigmaCompactSpace
      (compactDomains (I := I) (F := F →L[ℝ] F) (V := fun x ↦ V x →L[ℝ] V x) i) := fun i ↦ by
    let _ := (compactDomains (I := I) (F := F →L[ℝ] F)
      (V := fun x ↦ V x →L[ℝ] V x) i).isOpen.locallyCompactSpace
    infer_instance
  exact secondCountable_nativeCayleySectionDirections (k := k) σ J
    (compactFrames (I := I) (F := F →L[ℝ] F) (V := fun x ↦ V x →L[ℝ] V x))
    (compactDomains (I := I) (F := F →L[ℝ] F) (V := fun x ↦ V x →L[ℝ] V x))
    (fun _ ↦ Subset.rfl)
    (compactSectionAtlas (I := I) (F := F →L[ℝ] F)
      (V := fun x ↦ V x →L[ℝ] V x)).2.2.2.property S

end Compatible

end JainFirst.UREG
