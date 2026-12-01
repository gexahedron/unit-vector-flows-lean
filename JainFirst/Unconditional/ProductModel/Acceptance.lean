module

public import JainFirst.Unconditional.ProductModel.ProductMorse
public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.NativeInterface.V2.Application
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart

/-!
# The acceptance statement of the node `local-product-data`

Manuscript (`paper/v2_simplified_main/torus_generation_route.tex`, revision 6), §4.2,
first paragraph of the proof of Lemma 4.3 (`lem:product-raising`, "Infinitesimal Morse
criterion"): *Choose the small Morse Hamiltonian with one constant chord for each critical point
and reference caps in a Weinstein neighbourhood. Use regular strip data with the prescribed
curvature almost-complex structure at the bubbling boundary and regular interior variations, as
in [KS02]* (Khovanov–Seidel, *Quivers, Floer cohomology, and braid group actions*, §5c, proof of
Proposition 5.13: regularity by varying the almost complex structure in the interior of the
strip, keeping it fixed at the boundary). §4.3, Lemma `lem:edge`: *a small Hamiltonian image
represented in a Weinstein neighbourhood by the graph of [the differential of a height
function]*.

This file only **states** the node (it is a definition, not a result). The statement is about
the literal objects of the campaign: the ambient `Dart E → UnitSphere` with
`Floer.sphereProductForm`, the product structure `J₀ = Floer.V4.potentialProductStructure`, the
graph branes `NativeInterface.V2.graphBranes G φ .vertex` / `.edge` (parametrized by
`Floer.V4.vertexBraneParam`, `Floer.V4.edgeBraneParam`), the native pair regularity package
`NativeInterface.V2.PairRegularityAcceptance`, and the Morse functions of
`ProductModel.ProductMorse`.

* `WeinsteinChart Im emb`: a symplectic embedding of an open neighbourhood of the zero section
  of `T*P` (Tau Ceti's `CotangentBundle`, whose canonical form `CotangentBundle.symplecticForm`
  is `cotangentPairing` in the preferred coordinates, `symplecticForm_eval₂_eq_cotangentPairing`)
  into the sphere product, sending the zero section to the brane by `emb`.
* `WeinsteinCollar W`: fixed nested open neighbourhoods `inner ⊆ closure inner ⊆ outer ⊆
  closure outer ⊆ W.domain` of the zero section, `closure outer` compact, chosen with `W` before
  any smallness. The region `W.map '' (W.domain \ closure outer)` is a Hamiltonian-free collar.
* `IsCollarProfile W C f H₁`: a fixed smooth autonomous profile `H₁` on the sphere product,
  vanishing off `W.map '' C.outer` and equal to `f ∘ π` on `C.inner`.
* `LocalVertexProductData G φ W C H₁ ρ κ`: at closeness `ρ` and Hamiltonian bound `κ`, a strip
  datum whose Hamiltonian is `ε • H₁` with `0 < ε ≤ κ`, with `|H| ≤ κ`, `osc H ≤ κ` and
  `‖X_H‖ ≤ κ` in the round norm (`tangentSpaceCastModel`, which is the ambient Euclidean norm,
  `Floer.V4.norm_mvfderiv_sphereProductInclusion`); its chords are exactly one constant chord at
  each critical tuple `V → Fin 4`, with reference caps inside `W.map '' C.inner`; `J_t = J₀` at
  `t = 0, 1`; `J_t` within `ρ` of `J₀` pointwise and in `C²` in every preferred chart (unit
  windows around the chart centres, `t ∈ [0, 1]`); native pair regularity.
* `LocalProductAcceptance G φ`: there are a chart `W`, a collar `C` and a profile `H₁` (fixed
  geometry) such that for **every** `ρ > 0` and **every** `κ > 0` the data exist (so that the
  consumers may take `κ` below `min(2π, ε_escape)`, eq. (7), the escape threshold being
  determined by `W`, `C`, `H₁`); and the same for the edge product with `E → Fin 2`.

Revision (1 Dec 2026, agent `local-product2`, authorized by the coordinator after consult 016):
the collar and profile were moved before `ρ, κ` (previously `inner` was chosen with `κ`), the
Hamiltonian is supported in the outer collar set (previously only in the chart image), and the
explicit bounds `ε ≤ κ`, `osc H ≤ κ`, `‖X_H‖ ≤ κ` and the `C²` chart closeness of `J` were added.
Every change strengthens the previous statement.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold ENNReal

namespace JainFirst.Unconditional.ProductModel

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fₛ" => sphereProductForm (Dart E)
local notation "hσ" =>
  SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "J₀" => V4.potentialProductStructure (Dart E)

/-! ### Weinstein neighbourhoods of the two graph branes -/

/-- The canonical symplectic form of a cotangent model, `((a, α), (b, β)) ↦ β a - α b`
(Tau Ceti's `strongDualCotangentSymplecticForm`, `Σ dqᵢ ∧ dpᵢ`). In the preferred chart of the
cotangent bundle at a point `z` the tangent space at `z` is this model, and the canonical form
`TauCeti.CotangentBundle.symplecticForm` is this linear form in every bundle chart. -/
def cotangentPairing {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v w : F × (F →L[ℝ] ℝ)) : ℝ :=
  w.2 v.1 - v.2 w.1

/-- A **Weinstein chart** of a brane parametrized by `emb : P → Mₛ`: an injective smooth map of an
open neighbourhood of the zero section of `T*P`, onto an open set, which pulls the ambient form
back to the canonical form of `T*P` and sends the zero section to `emb`. -/
structure WeinsteinChart {F Hm : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Hm] (Im : ModelWithCorners ℝ F Hm)
    {P : Type} [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] (emb : P → Mₛ) where
  /-- The open neighbourhood of the zero section. -/
  domain : Set (CotangentBundle Im P)
  isOpen_domain : IsOpen domain
  zero_mem : ∀ q : P, (⟨q, 0⟩ : CotangentBundle Im P) ∈ domain
  /-- The embedding. -/
  map : CotangentBundle Im P → Mₛ
  smooth : ContMDiffOn (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) Iₛ ∞ map domain
  injOn : InjOn map domain
  isOpen_image : IsOpen (map '' domain)
  zero_section : ∀ q : P, map ⟨q, 0⟩ = emb q
  /-- The pullback of the ambient form is the canonical form of `T*P`. -/
  symplectic : ∀ z ∈ domain, ∀ v w : F × (F →L[ℝ] ℝ),
    (Fₛ).eval₂ (map z) (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) Iₛ map z v)
        (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) Iₛ map z w) = cotangentPairing v w

/-- The distance of two endomorphisms of a tangent space of the sphere product, measured by the
operator norm in the model `Dart E → ℝ²` of the preferred chart at the point. -/
def tangentEndDist (x : Mₛ) (S T : TangentSpace Iₛ x →L[ℝ] TangentSpace Iₛ x) : ℝ :=
  ‖(tangentSpaceCastModel Iₛ x :
      TangentSpace Iₛ x →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∘L (S - T) ∘L
    ((tangentSpaceCastModel Iₛ x).symm :
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] TangentSpace Iₛ x)‖

/-! ### Fixed collars and profiles -/

/-- **A collar of a Weinstein chart**: fixed nested open neighbourhoods of the zero section,
`inner ⊆ closure inner ⊆ outer ⊆ closure outer ⊆ W.domain`, with `closure outer` compact. They are
chosen with the chart, before any smallness. -/
structure WeinsteinCollar {F Hm : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm}
    {P : Type} [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] {emb : P → Mₛ}
    (W : WeinsteinChart (E := E) Im emb) where
  /-- The inner neighbourhood, on which the Hamiltonian is the Morse model. -/
  inner : Set (CotangentBundle Im P)
  /-- The outer neighbourhood, outside of which the Hamiltonian vanishes. -/
  outer : Set (CotangentBundle Im P)
  isOpen_inner : IsOpen inner
  isOpen_outer : IsOpen outer
  zero_mem : ∀ q : P, (⟨q, 0⟩ : CotangentBundle Im P) ∈ inner
  closure_inner_subset : closure inner ⊆ outer
  isCompact_closure_outer : IsCompact (closure outer)
  closure_outer_subset : closure outer ⊆ W.domain

/-- **A collar profile**: a fixed smooth autonomous function on the sphere product, vanishing
outside the image of the outer collar set and equal to `f ∘ π` on the inner one. -/
def IsCollarProfile {F Hm : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm}
    {P : Type} [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] {emb : P → Mₛ}
    {W : WeinsteinChart (E := E) Im emb} (C : WeinsteinCollar W) (f : P → ℝ) (H₁ : Mₛ → ℝ) :
    Prop :=
  ContMDiff Iₛ 𝓘(ℝ) ∞ H₁ ∧ (∀ x, x ∉ W.map '' C.outer → H₁ x = 0) ∧
    ∀ z ∈ C.inner, H₁ (W.map z) = f z.proj

/-- **The Hamiltonian clauses** of a strip datum `A` at bound `κ` for the profile `H₁`:
`A.hamiltonian = ε • H₁` with `0 < ε ≤ κ`, and `|H| ≤ κ`, `osc H ≤ κ`, `‖X_H‖ ≤ κ`, the last in
the round norm of the tangent spaces (the norm of the preferred chart at the point). -/
def SmallProfileHamiltonian (A : StripData Fₛ) (H₁ : Mₛ → ℝ) (ε κ : ℝ) : Prop :=
  0 < ε ∧ ε ≤ κ ∧ (∀ t x, A.hamiltonian (t, x) = ε * H₁ x) ∧
    (∀ t x, |A.hamiltonian (t, x)| ≤ κ) ∧
    (∀ t x y, A.hamiltonian (t, x) - A.hamiltonian (t, y) ≤ κ) ∧
    ∀ t x, ‖(tangentSpaceCastModel Iₛ x :
        TangentSpace Iₛ x →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
      ((Fₛ).hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x)‖ ≤ κ

/-- **The structure clauses** of a strip datum `A` at closeness `ρ`: `J_t = J₀` at `t = 0, 1`;
`J_t` within `ρ` of `J₀` at every point, in the operator norm of the preferred chart; and within
`ρ` of `J₀` in `C²` jointly in `(t, x)`: in the preferred chart at every point `x₀`, on the unit
window around the chart centre and for `t ∈ [0, 1]`, the derivatives of order `≤ 2` of the
difference of the coordinate expressions are bounded by `ρ`. -/
def CloseStructure (A : StripData Fₛ) (ρ : ℝ) : Prop :=
  (∀ x : Mₛ, A.complexStructure.tangentEndomorphism (0, x) = (J₀).toEndomorphism x ∧
      A.complexStructure.tangentEndomorphism (1, x) = (J₀).toEndomorphism x) ∧
    (∀ (t : ℝ) (x : Mₛ),
      tangentEndDist x (A.complexStructure.tangentEndomorphism (t, x)) ((J₀).toEndomorphism x) ≤
        ρ) ∧
    ∀ (x₀ : Mₛ) (z : ℝ × (Dart E → EuclideanSpace ℝ (Fin 2))), z.1 ∈ Icc (0 : ℝ) 1 →
      dist z.2 (extChartAt Iₛ x₀ x₀) ≤ 1 → ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k (fun z' : ℝ × (Dart E → EuclideanSpace ℝ (Fin 2)) ↦
          A.complexStructure.inChart (0, x₀) z' - (J₀).inChart x₀ z'.2) z‖ ≤ ρ

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The vertex brane as a subset of the sphere product (the support of
`graphBranes G φ .vertex`). -/
abbrev vertexSupport : Set Mₛ := Floer.V2.graphLabels G Floer.V2.Label.vertex

/-- The edge brane as a subset of the sphere product (the support of
`graphBranes G φ .edge`). -/
abbrev edgeSupport : Set Mₛ := Floer.V2.graphLabels G Floer.V2.Label.edge

/-! ### The vertex product -/

/-- **The local data of the vertex product at one smallness level**, relative to a Weinstein
chart `W` of the vertex brane, a collar `C` and a profile `H₁` (fixed before `ρ`, `κ`): a strip
datum `A` with

* (a) Hamiltonian `ε • H₁` with the bounds of `SmallProfileHamiltonian` (on `C.inner` it is
  `ε · vertexProductMorse ∘ π` when `H₁` is a collar profile of the Morse function); its chords
  are exactly one constant chord at each critical tuple `a : V → Fin 4` (native nondegeneracy is
  the nondegeneracy clause of `PairRegularityAcceptance`);
* (b) a reference cap of every chord inside `W.map '' C.inner`;
* (c) the structure clauses `CloseStructure A ρ` and native pair regularity of every strip
  (`PairRegularityAcceptance`, exponent `4`, some weight `δ` and end gaps). -/
def LocalVertexProductData (W : WeinsteinChart (vertexModel V) (V4.vertexBraneParam G φ))
    (C : WeinsteinCollar W) (H₁ : Mₛ → ℝ) (ρ κ : ℝ) : Prop :=
  ∃ (ε : ℝ) (A : StripData Fₛ) (δ : ℝ)
    (gap : HamiltonianChord A (vertexSupport G) (vertexSupport G) → ℝ)
    (chord : (V → Fin 4) ≃ HamiltonianChord A (vertexSupport G) (vertexSupport G)),
    SmallProfileHamiltonian A H₁ ε κ ∧
    (∀ a s, (chord a).val s = V4.vertexBraneParam G φ (vertexMorseCritical a)) ∧
    (∀ g : HamiltonianChord A (vertexSupport G) (vertexSupport G),
      ∃ c : SelfChordReferenceCap (vertexSupport G) g.val g.property.1 g.property.2.1,
        ∀ p, c.map p ∈ W.map '' C.inner) ∧
    CloseStructure A ρ ∧
    PairRegularityAcceptance A (L₀ := vertexSupport G) (L₁ := vertexSupport G) hσ
      (graphBranes G φ .vertex) (graphBranes G φ .vertex) 4 δ (V4.chordFlow A 0) gap

/-! ### The edge product -/

section Edge

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

/-- **The local data of the edge product at one smallness level**: as
`LocalVertexProductData`, for the antidiagonal brane, the separated height function
`edgeProductMorse`, and the critical tuples `b : E → Fin 2`. -/
def LocalEdgeProductData (W : WeinsteinChart (edgeModel E) (V4.edgeBraneParam (E := E)))
    (C : WeinsteinCollar W) (H₁ : Mₛ → ℝ) (ρ κ : ℝ) : Prop :=
  ∃ (ε : ℝ) (A : StripData Fₛ) (δ : ℝ)
    (gap : HamiltonianChord A (edgeSupport G) (edgeSupport G) → ℝ)
    (chord : (E → Fin 2) ≃ HamiltonianChord A (edgeSupport G) (edgeSupport G)),
    SmallProfileHamiltonian A H₁ ε κ ∧
    (∀ b s, (chord b).val s = V4.edgeBraneParam (edgeMorseCritical b)) ∧
    (∀ g : HamiltonianChord A (edgeSupport G) (edgeSupport G),
      ∃ c : SelfChordReferenceCap (edgeSupport G) g.val g.property.1 g.property.2.1,
        ∀ p, c.map p ∈ W.map '' C.inner) ∧
    CloseStructure A ρ ∧
    PairRegularityAcceptance A (L₀ := edgeSupport G) (L₁ := edgeSupport G) hσ
      (graphBranes G φ .edge) (graphBranes G φ .edge) 4 δ (V4.chordFlow A 0) gap

/-- **The acceptance statement of `local-product-data`.** There are Weinstein charts of the two
graph branes, with collars and collar profiles of the two separated Morse functions (all fixed
before any smallness), such that for every closeness `ρ > 0` to `J₀` and every Hamiltonian bound
`κ > 0` the local vertex and edge product data exist. -/
def LocalProductAcceptance : Prop :=
  (∃ (W : WeinsteinChart (vertexModel V) (V4.vertexBraneParam G φ)) (C : WeinsteinCollar W)
      (H₁ : Mₛ → ℝ), IsCollarProfile C (vertexProductMorse V) H₁ ∧
    ∀ ρ > 0, ∀ κ > 0, LocalVertexProductData G φ W C H₁ ρ κ) ∧
  (∃ (W : WeinsteinChart (edgeModel E) (V4.edgeBraneParam (E := E))) (C : WeinsteinCollar W)
      (H₁ : Mₛ → ℝ), IsCollarProfile C (edgeProductMorse E) H₁ ∧
    ∀ ρ > 0, ∀ κ > 0, LocalEdgeProductData G φ W C H₁ ρ κ)

end Edge

end JainFirst.Unconditional.ProductModel
