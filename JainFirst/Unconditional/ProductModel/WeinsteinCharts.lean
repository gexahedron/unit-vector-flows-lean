module

public import JainFirst.Unconditional.ProductModel.Acceptance
public import JainFirst.Unconditional.ProductModel.WeinsteinNeighbourhood
public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Application

/-!
# Weinstein charts of the vertex and edge branes (node `local-product-data`, step 1b)

Manuscript (`paper/v2_simplified_main/torus_generation_route.tex`, revision 6), §4.2, proof
of Lemma 4.3 (*reference caps in a Weinstein neighbourhood*) and §4.3, Lemma `lem:edge` (*a small
Hamiltonian image represented in a Weinstein neighbourhood by the graph of its differential*).
The Weinstein neighbourhoods are those of Weinstein's Lagrangian neighbourhood theorem
(McDuff–Salamon, *Introduction to Symplectic Topology*, 3rd ed., Theorem 3.4.13 and Corollary
3.4.14), proved in `ProductModel.WeinsteinNeighbourhood` by the relative Moser argument, here
applied to the literal graph branes `Floer.V4.vertexBraneParam G φ` and
`Floer.V4.edgeBraneParam`, which are compact Lagrangian embeddings
(`Floer.V4.graphLagrangianObligation`), with the compatible product structure
`J₀ = Floer.V4.potentialProductStructure` (`Native.Slice.Block.productStructure_compatible`).

* `symplecticForm_eval₂_eq_cotangentPairing`: the canonical symplectic form of `T*P`, at every
  covector and in the preferred tangent coordinates used by `mfderiv`, is
  `cotangentPairing (a, α) (b, β) = β a - α b`. Hence the field `WeinsteinChart.symplectic`
  says exactly that the chart pulls the ambient form back to the canonical form.
* `nonempty_weinsteinChart_of_isLagrangianEmbedding`: every compact Lagrangian embedding into
  the sphere product has a Weinstein chart.
* `nonempty_vertexWeinsteinChart`, `nonempty_edgeWeinsteinChart`: step 1b of the node.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ProductModel

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false

/-- **The canonical form of `T*P` in the preferred coordinates is `cotangentPairing`.** At every
covector `z`, Tau Ceti's canonical symplectic form `CotangentBundle.symplecticForm = -dλ`,
evaluated on tangent vectors in the preferred chart at `z` (the coordinates of `mfderiv`), is
`β a - α b` (`CotangentBundle.eval₂_symplecticForm`). -/
theorem symplecticForm_eval₂_eq_cotangentPairing {F Hm P : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm} [TopologicalSpace P]
    [ChartedSpace Hm P] [IsManifold Im ∞ P] (z : CotangentBundle Im P)
    (v w : F × (F →L[ℝ] ℝ)) :
    (CotangentBundle.symplecticForm Im P).eval₂ z v w = cotangentPairing v w :=
  (CotangentBundle.eval₂_symplecticForm z v w).trans
    (strongDualCotangentSymplecticForm_apply (V := F) v w)

variable {V E : Type} [Fintype V] [Fintype E]

/-- **Every compact Lagrangian embedding into the sphere product has a Weinstein chart**
(Weinstein's Lagrangian neighbourhood theorem, `exists_weinsteinChart`, for the round product
form and the compatible product structure `J₀`). -/
theorem nonempty_weinsteinChart_of_isLagrangianEmbedding {F Hm P : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace Hm]
    {Im : ModelWithCorners ℝ F Hm} [Im.Boundaryless] [TopologicalSpace P] [ChartedSpace Hm P]
    [IsManifold Im ∞ P] [CompactSpace P] [Nonempty P] {emb : P → Dart E → UnitSphere}
    (h : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding Im
      emb) :
    Nonempty (WeinsteinChart Im emb) := by
  let f : SmoothEmbedding Im (sphereProductModel (Dart E)) ∞ P (Dart E → UnitSphere) :=
    ⟨⟨emb, h.isSmoothEmbedding.contMDiff⟩, h.isSmoothEmbedding⟩
  have hW := exists_weinsteinChart (sphereProductForm_isSymplectic (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E)) f h.isLagrangianMap
  refine hW.elim fun U hU ↦ hU.elim fun Ψ hΨ ↦ ⟨?_⟩
  exact
    { domain := U
      isOpen_domain := hΨ.1
      zero_mem := hΨ.2.1
      map := Ψ
      smooth := hΨ.2.2.1
      injOn := hΨ.2.2.2.1
      isOpen_image := hΨ.2.2.2.2.1
      zero_section := hΨ.2.2.2.2.2.1
      symplectic := fun z hz v w ↦ (hΨ.2.2.2.2.2.2 z hz v w).trans
        (symplecticForm_eval₂_eq_cotangentPairing z v w) }

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Step 1b, vertex brane.** The vertex brane `vertexBraneParam G φ` has a Weinstein chart. -/
theorem nonempty_vertexWeinsteinChart :
    Nonempty (WeinsteinChart (vertexModel V) (V4.vertexBraneParam G φ)) :=
  nonempty_weinsteinChart_of_isLagrangianEmbedding (V4.graphLagrangianObligation G φ .vertex)

/-- **Step 1b, edge brane.** The antidiagonal edge brane `edgeBraneParam` has a Weinstein
chart. (The edge brane does not depend on the graph; its Lagrangian property is read off the
graph-brane obligation `graphLagrangianObligation G φ .edge` of any graph with incidence
enumeration.) -/
theorem nonempty_edgeWeinsteinChart (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    Nonempty (WeinsteinChart (edgeModel E) (V4.edgeBraneParam (E := E))) :=
  nonempty_weinsteinChart_of_isLagrangianEmbedding (V4.graphLagrangianObligation G φ .edge)

/-- A fixed Weinstein chart of the vertex brane (chosen once; step 1c works relative to it). -/
def vertexWeinsteinChart : WeinsteinChart (vertexModel V) (V4.vertexBraneParam G φ) :=
  Classical.choice (nonempty_vertexWeinsteinChart G φ)

/-- A fixed Weinstein chart of the edge brane. -/
def edgeWeinsteinChart (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : WeinsteinChart (edgeModel E) (V4.edgeBraneParam (E := E)) :=
  Classical.choice (nonempty_edgeWeinsteinChart G φ)

end JainFirst.Unconditional.ProductModel
