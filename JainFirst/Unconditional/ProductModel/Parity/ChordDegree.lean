module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree

/-!
# The geometric chord degree of an arbitrary strip datum on the graph branes

Nodes `minimum-parity` and `edge-tuple-parity` (manuscript
`paper/v2_simplified_main/torus_generation_route.tex`, revision 6, §4.3, Lemma `lem:edge`:
*the local graph-of-a-Hessian index computation gives their Morse parities*; §5). The only
geometric chord degree of the project is `Floer.V4.roundGraphHeightChordGeometricDegree`, defined
for the selected height pairs `roundGraphHeightPairData G φ X Y`. The local product model uses
other strip data (`ProductModel.vertex_smallHamiltonian`, `ProductModel.edge_smallHamiltonian`),
so its chords need the same degree for an arbitrary strip datum on the graph branes.

* `graphChordGeometricDegree G φ pair X Y g`: the verbatim generalization (approved by the
  coordinator, 1 Dec 2026): the ordered symplectic pairing determinant of the lower brane frame and
  the reverse-flowed upper brane frame (`chordFlow pair 1 0`), both in the positive product bases
  `graphBraneChordPositiveBasis`, read by `orientedIntersectionDegree`; `0` for the empty product.
* `roundGraphHeightChordGeometricDegree_eq_graphChordGeometricDegree`: on the selected pairs it is
  the existing degree, by `rfl`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ProductModel.Parity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)


variable (pair : StripData (sphereProductForm (Dart E))) (X Y : Option V2.Label)
  (g : HamiltonianChord (I := sphereProductModel (Dart E)) pair (V2.decoratedLabels G X)
    (V2.decoratedLabels G Y))

theorem graphChord_lower_preimage : g.val chordStart ∈ range (graphBranes G φ (V2.decoration X)).embedding := by
  rw [← BraneData.support, graphBranes_support]
  exact g.property.1

theorem graphChord_upper_preimage : g.val chordFinish ∈ range (graphBranes G φ (V2.decoration Y)).embedding := by
  rw [← BraneData.support, graphBranes_support]
  exact g.property.2.1

/-- The lower brane parameter of the chord start. -/
def graphChordLowerParam : (graphBranes G φ (V2.decoration X)).carrier :=
  (graphChord_lower_preimage G φ pair X Y g).choose

/-- The upper brane parameter of the chord end. -/
def graphChordUpperParam : (graphBranes G φ (V2.decoration Y)).carrier :=
  (graphChord_upper_preimage G φ pair X Y g).choose

theorem graphChordLowerParam_image :
    (graphBranes G φ (V2.decoration X)).embedding (graphChordLowerParam G φ pair X Y g) = g.val chordStart :=
  (graphChord_lower_preimage G φ pair X Y g).choose_spec

theorem graphChordUpperParam_image :
    (graphBranes G φ (V2.decoration Y)).embedding (graphChordUpperParam G φ pair X Y g) = g.val chordFinish :=
  (graphChord_upper_preimage G φ pair X Y g).choose_spec

/-- The lower frame: the oriented brane differential at the lower parameter. -/
def graphChordLowerFrame [Nonempty (Dart E)] : (Fin (Fintype.card (Dart E)) → ℝ) →ₗ[ℝ] TangentSpace (sphereProductModel (Dart E)) (g.val chordStart) :=
  let a := graphChordLowerParam G φ pair X Y g
  let β := graphBraneChordPositiveBasis G φ (V2.decoration X) a
  (tangentSpaceCast (sphereProductModel (Dart E)) ((graphBranes G φ (V2.decoration X)).embedding a) (g.val chordStart)).toLinearMap ∘ₗ
    (mfderiv (graphBranes G φ (V2.decoration X)).model (sphereProductModel (Dart E)) (graphBranes G φ (V2.decoration X)).embedding a).toLinearMap ∘ₗ β.equivFun.symm.toLinearMap

/-- The upper frame: the differential of the reverse flow `chordFlow pair 1 0` of the upper brane
at the upper parameter. -/
def graphChordUpperFrame [Nonempty (Dart E)] : (Fin (Fintype.card (Dart E)) → ℝ) →ₗ[ℝ] TangentSpace (sphereProductModel (Dart E)) (g.val chordStart) :=
  let b := graphChordUpperParam G φ pair X Y g
  let β := graphBraneChordPositiveBasis G φ (V2.decoration Y) b
  let F := chordFlow pair 1 0 ∘ (graphBranes G φ (V2.decoration Y)).embedding
  (tangentSpaceCast (sphereProductModel (Dart E)) (F b) (g.val chordStart)).toLinearMap ∘ₗ
    (mfderiv (graphBranes G φ (V2.decoration Y)).model (sphereProductModel (Dart E)) F b).toLinearMap ∘ₗ β.equivFun.symm.toLinearMap

/-- The ordered pairing determinant of the two oriented chord frames. -/
def graphChordIntersectionDeterminant [Nonempty (Dart E)] : ℝ :=
  (symplecticBoundaryPairingMatrix ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate.symplecticFormAt (g.val chordStart))
    (graphChordLowerFrame G φ pair X Y g) (graphChordUpperFrame G φ pair X Y g)).det

/-- **The geometric chord degree of an arbitrary strip datum on the graph branes**: the ordered
intersection sign of the two oriented chord frames; `0` for the empty product. -/
def graphChordGeometricDegree : ZMod 2 := by
  classical
  exact if h : Nonempty (Dart E) then
    letI := h
    orientedIntersectionDegree (graphChordIntersectionDeterminant G φ pair X Y g)
  else 0

/-- On the selected height pairs the generalized degree is the existing one. -/
theorem roundGraphHeightChordGeometricDegree_eq_graphChordGeometricDegree
    (X Y : Option V2.Label)
    (g : HamiltonianChord (I := sphereProductModel (Dart E)) (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) :
    roundGraphHeightChordGeometricDegree G φ X Y g =
      graphChordGeometricDegree G φ (roundGraphHeightPairData G φ X Y) X Y g := by
  unfold roundGraphHeightChordGeometricDegree graphChordGeometricDegree
  rfl

end JainFirst.Unconditional.ProductModel.Parity
