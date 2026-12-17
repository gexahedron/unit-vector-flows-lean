module

public import JainFirst.NativeInterface.V2.Data
public import JainFirst.NativeInterface.Weights
public import JainFirst.RelativeMonotonicity
public import JainFirst.TrineOrientation
public import JainFirst.Floer.V4.Cards.Generators2Branes
public import JainFirst.Floer.V4.DiscPotentials
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.TrineLagrangian
import all JainFirst.RelativeMonotonicity

/-!
# V2 sphere-product application conventions

V1 map: every declaration of `NativeInterface.Weights` is unchanged, re-exported.
This package adds the missing application hypotheses; the field used for unsigned
counts is exactly `Floer.K`, so characteristic two is enforced in the type.

The actual graph parametrizations, their supports, compact smooth embeddings, local
monotonicity and Maslov divisibility are reused below. Product Lagrangian/orientation,
product relative-area and tangent-Maslov comparisons, and the geometric zero potentials
remain explicit obligations. Neither a source's availability nor an algebraic potential
calculation discharges those obligations. Minimal Chern two is an obligation about the
sum of Euler pairings of the actual complex tangent line factors, not a free index map.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace JainFirst.NativeInterface.V2

/-- Integral second homology in the canonical lifted coefficient object used by Euler
classes. `ULift ℤ` is the same integral coefficient group, with explicit universe lift. -/
abbrev IntegralChernHomology (N : ℕ) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Fin N → UnitSphere))

/-- First Chern evaluation of the product tangent: the sum of the actual complex
Euler pairings of its tangent-line factors, pulled back by the sphere coordinates. -/
@[no_expose] def sphereProductChern (N : ℕ) (B : IntegralChernHomology N) : ℤ :=
  ∑ i : Fin N,
    let f : C(Fin N → UnitSphere, OnePoint ℂ) :=
      ⟨fun x ↦ OnePoint.homeomorphSphere.symm (x i),
        OnePoint.homeomorphSphere.symm.continuous.comp (continuous_apply i)⟩
    let e : ULift ℤ := ((TopCat.of (OnePoint ℂ)).singularKronecker
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ 2
      (complexEulerClass ℂ (TangentSpace 𝓘(ℂ) : OnePoint ℂ → Type)
        (r := 0) (by simp))).hom
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom B)
    e.down

/-- Minimal Chern number two, including attainment. Requires `N>0` in applications.
This concerns the actual tangent-line Euler class, not a user-chosen homomorphism. -/
def SphereChernTwo (N : ℕ) : Prop :=
  0 < N ∧ (∀ B, Even (sphereProductChern N B)) ∧ ∃ B, sphereProductChern N B = 2

/-- Chern-one sphere classes are excluded by the accepted geometric Chern convention. -/
theorem SphereChernTwo.ne_one {N : ℕ} (h : SphereChernTwo N)
    (B : IntegralChernHomology N) : sphereProductChern N B ≠ 1 := by
  intro he
  have hh := h.2.1 B
  rw [he] at hh
  exact (by decide : ¬ Even (1 : ℤ)) hh

section Conventions

variable {N : ℕ} {O : Type} [Countable O]
  (L : O → Set (Fin N → UnitSphere))
  (D : Geometry (form := Floer.sphereProductForm (Fin N)) L)
  (branes : O → BraneData (Floer.sphereProductModel (Fin N)) (Fin N → UnitSphere))
  (J : O → SmoothAlmostComplexStructure (Floer.sphereProductModel (Fin N))
    (Fin N → UnitSphere))
  (μ : ∀ a, Floer.DiscClass (L a) →+ ℤ)

/-- Geometric Maslov normalization on every smooth disc, in every extending complex
frame. The boundary loop must be exactly the image of the actual tangent bundle.
The frame is required to extend smoothly over the disc, not just its boundary. -/
def MaslovRealization : Prop :=
  ∀ a (u : Floer.Disc (Floer.sphereProductModel (Fin N)) (L a)),
    ∃ (frame : ∀ w : ℂ, TangentSpace (Floer.sphereProductModel (Fin N)) (u w) ≃L[ℝ]
      (Fin N → ℂ)) (loop : TotallyRealLoop (Fin N → ℂ)),
    (∀ v : Fin N → ℂ, ContMDiffOn 𝓘(ℝ, ℂ)
      ((Floer.sphereProductModel (Fin N)).prod
        𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2))) ∞
      (fun w ↦ Bundle.TotalSpace.mk' (Fin N → EuclideanSpace ℝ (Fin 2)) (u w)
        ((frame w).symm v)) Floer.closedDisc) ∧
    (∀ w ∈ Floer.closedDisc, ∀ v,
      frame w (J a (u w) v) = Complex.I • frame w v) ∧
    (∀ t : unitInterval, ∀ v,
      frame (Circle.exp (2 * Real.pi * t) : ℂ) v ∈ loop t ↔
        (branes a).TangentAt (u (Circle.exp (2 * Real.pi * t) : ℂ)) v) ∧
    μ a u.relClass = loop.maslovIndex

variable {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Floer.Kˣ))
    (TopCat.of (Fin N → UnitSphere))}
  (β : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin N → UnitSphere)) (L a))
    (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ)

/-- All paper conventions, for the same branes, boundary structures and common twist.
Finite evaluation fibres and zero potential are geometric obligations at reference points
and actual chord endpoints.
Parity is required of the same native counts, after their actual finiteness is proved. -/
def ApplicationConventions : Prop :=
  SphereChernTwo N ∧ (Floer.sphereProductForm (Fin N)).IsSymplectic ∧
    (∀ a, (branes a).support = L a ∧
      (branes a).Valid (Floer.sphereProductForm_isSymplectic (Fin N)).isNondegenerate ∧
      TauCeti.Orientable (branes a).model (branes a).carrier) ∧
    MaslovRealization L branes J μ ∧
    (∀ a (u : Floer.Disc (Floer.sphereProductModel (Fin N)) (L a)),
      u.area (Floer.sphereProductForm (Fin N)) = Real.pi * (μ a u.relClass : ℝ)) ∧
    (∀ a B, Even (μ a B) ∧ (0 < μ a B → 2 ≤ μ a B)) ∧
    BoundaryStructures D J ∧
    (∃ (reference : ∀ a, L a)
      (finiteReference : ∀ a, Finite (Floer.MaslovTwoEvaluationFiber (J a) (μ a) (reference a)))
      (finiteLower : ∀ a b (x : D.Generators a b), Finite
        (Floer.MaslovTwoEvaluationFiber (J a) (μ a) ⟨x.val Floer.chordStart, x.property.1⟩))
      (finiteUpper : ∀ a b (x : D.Generators a b), Finite
        (Floer.MaslovTwoEvaluationFiber (J b) (μ b) ⟨x.val Floer.chordFinish, x.property.2.1⟩)),
      (letI := finiteReference
        ∀ a, Floer.discPotential (J a) (β a) (μ a) (reference a) = 0) ∧
      (letI := finiteLower
        ∀ a b (x : D.Generators a b), Floer.discPotential (J a) (β a) (μ a)
          ⟨x.val Floer.chordStart, x.property.1⟩ = 0) ∧
      (letI := finiteUpper
        ∀ a b (x : D.Generators a b), Floer.discPotential (J b) (β b) (μ b)
          ⟨x.val Floer.chordFinish, x.property.2.1⟩ = 0)) ∧
    D.RigidFiniteness ∧
    (∃ finiteCounts : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z),
      letI := finiteCounts
      D.CountParity)

end Conventions

section GraphPresentations

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The paper's actual `L_V`, `L_E`, and Clifford torus in one presentation family. -/
@[no_expose] def graphBranes (a : Floer.V2.Label) :
    BraneData (Floer.sphereProductModel (Dart E)) (Dart E → UnitSphere) :=
  match a with
  | .vertex =>
      { modelSpace := V → Fin 3 → ℝ
        chartSpace := ModelPi (fun _ : V ↦ Fin 3 → ℝ)
        model := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
        carrier := V → TrineLevel
        embedding := Floer.V4.vertexBraneParam G φ }
  | .edge =>
      { modelSpace := E → EuclideanSpace ℝ (Fin 2)
        chartSpace := ModelPi (fun _ : E ↦ EuclideanSpace ℝ (Fin 2))
        model := Floer.sphereProductModel E
        carrier := E → UnitSphere
        embedding := Floer.V4.edgeBraneParam }
  | .torus =>
      { modelSpace := Dart E → EuclideanSpace ℝ (Fin 1)
        chartSpace := ModelPi (fun _ : Dart E ↦ EuclideanSpace ℝ (Fin 1))
        model := ModelWithCorners.pi (fun _ : Dart E ↦ 𝓡 1)
        carrier := Dart E → Circle
        embedding := Floer.V4.torusBraneParam }

/-- The three supports are literally the paper's graph-labelled constraints. -/
theorem graphBranes_support (a : Floer.V2.Label) :
    (graphBranes G φ a).support = Floer.V2.graphLabels G a := by
  cases a
  · exact Floer.V4.range_vertexBraneParam G φ
  · exact Floer.V4.range_edgeBraneParam
  · exact Floer.V4.range_torusBraneParam

/-- Smooth compact topological embeddings of the three actual graph branes are integrated.
The immersion part is supplied by the separate Lagrangian-embedding obligation. -/
theorem graphBranes_embedded (a : Floer.V2.Label) :
    ContMDiff (graphBranes G φ a).model (Floer.sphereProductModel (Dart E))
      ∞ (graphBranes G φ a).embedding ∧
      Topology.IsEmbedding (graphBranes G φ a).embedding ∧
      IsCompact (graphBranes G φ a).support := by
  cases a <;> dsimp [graphBranes, BraneData.support]
  · exact ⟨Floer.V4.contMDiff_vertexBraneParam G φ,
      Floer.V4.isEmbedding_vertexBraneParam G φ,
      isCompact_range (Floer.V4.contMDiff_vertexBraneParam G φ).continuous⟩
  · exact ⟨Floer.V4.contMDiff_edgeBraneParam, Floer.V4.isEmbedding_edgeBraneParam,
      isCompact_range Floer.V4.contMDiff_edgeBraneParam.continuous⟩
  · exact ⟨Floer.V4.contMDiff_torusBraneParam, Floer.V4.isEmbedding_torusBraneParam,
      isCompact_range Floer.V4.contMDiff_torusBraneParam.continuous⟩

/-- The precise remaining geometric input to turn the three embeddings into valid branes. -/
def GraphLagrangianObligation : Prop :=
  ∀ a : Floer.V2.Label,
    (Floer.sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      (graphBranes G φ a).model (graphBranes G φ a).embedding

/-- Only the explicit product Lagrangian obligation remains in this validity adapter. -/
theorem graphBranes_valid (h : GraphLagrangianObligation G φ) (a : Floer.V2.Label) :
    (graphBranes G φ a).Valid
      (Floer.sphereProductForm_isSymplectic (Dart E)).isNondegenerate :=
  ⟨by cases a <;> dsimp [graphBranes] <;> infer_instance,
    h a, (graphBranes_embedded G φ a).2.2⟩

end GraphPresentations

/-- The two local building blocks have the same proved monotonicity constant `π`. -/
theorem local_common_monotonicity :
    (∀ B : IntegralTrineRelativeSecondHomology,
      trineRelativeArea B = Real.pi * (trineRelativeMaslov B : ℝ)) ∧
    (∀ B : ↥(antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2),
      antidiagonalRelativeArea B = Real.pi * (antidiagonalRelativeMaslov B : ℝ)) :=
  ⟨trineRelativeArea_eq_pi_mul_maslov, antidiagonalRelativeArea_eq_pi_mul_maslov⟩

/-- The local trine and edge Maslov values have the required lower bound when positive. -/
theorem local_minimal_maslov_bounds :
    (∀ B : IntegralTrineRelativeSecondHomology,
      0 < trineRelativeMaslov B → 2 ≤ trineRelativeMaslov B) ∧
    (∀ B : ↥(antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2),
      0 < antidiagonalRelativeMaslov B → 4 ≤ antidiagonalRelativeMaslov B) := by
  constructor
  · intro B hB
    exact Int.le_of_dvd hB (even_iff_two_dvd.mp (trineRelativeMaslov_even B))
  · intro B hB
    exact Int.le_of_dvd hB (four_dvd_antidiagonalRelativeMaslov B)

/-- The integrated edge Maslov map has no Maslov-two evaluation points, for every
actual boundary structure. Its identification with the geometric Maslov index remains
part of `MaslovRealization`, rather than an extra analytic premise here. -/
theorem graph_edge_finite_evaluation {E : Type} [Fintype E]
    (J : SmoothAlmostComplexStructure (Floer.sphereProductModel (Dart E))
      (Dart E → UnitSphere)) (p : Graph.edgeConstraint E) :
    Finite (Floer.MaslovTwoEvaluationFiber J (Floer.V4.edgeMaslov (E := E)) p) :=
  Floer.V4.finite_edgeEvaluationFiber J p

/-- The actual geometric edge-potential sum is already zero for the integrated edge
Maslov map and prescribed common lift; its finite-fibre instance is proved, not assumed. -/
theorem graph_edge_potential_zero {E : Type} [Fintype E] {q : Dart E → Floer.Kˣ}
    (β : Floer.Lift (Graph.edgeBranePair E) (Floer.twistingClass q))
    (J : SmoothAlmostComplexStructure (Floer.sphereProductModel (Dart E))
      (Dart E → UnitSphere)) (p : Graph.edgeConstraint E) :
    letI := graph_edge_finite_evaluation J p
    Floer.discPotential J β (Floer.V4.edgeMaslov (E := E)) p = 0 := by
  let := graph_edge_finite_evaluation J p
  exact Floer.V4.edge_discPotential_eq_zero β J p

/-- The canonical finite-coordinate permutation from actual darts to `Fin N`. -/
def graphAmbientIndexEquiv {E : Type} [Fintype E] :
    (Dart E → UnitSphere) ≃ₜ (Fin (Fintype.card (Dart E)) → UnitSphere) :=
  Homeomorph.piCongrLeft (Y := fun _ : Fin (Fintype.card (Dart E)) ↦ UnitSphere)
    (Fintype.equivFin (Dart E))

/-- The exact graph supports in the `M=(S²)^N` convention, by coordinate permutation. -/
def graphLabelsOnFin {V E : Type} [Fintype E] (G : Graph V E) (a : Floer.V2.Label) :
    Set (Fin (Fintype.card (Dart E)) → UnitSphere) :=
  graphAmbientIndexEquiv '' Floer.V2.graphLabels G a

/-- The same actual graph brane parametrizations, with only ambient coordinates renamed. -/
@[no_expose] def graphBranesOnFin {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Floer.V2.Label) :
    BraneData (Floer.sphereProductModel (Fin (Fintype.card (Dart E))))
      (Fin (Fintype.card (Dart E)) → UnitSphere) :=
  let b := graphBranes G φ a
  { modelSpace := b.modelSpace
    normedGroup := b.normedGroup
    normedSpace := b.normedSpace
    finiteDimension := b.finiteDimension
    chartSpace := b.chartSpace
    chartTopology := b.chartTopology
    model := b.model
    carrier := b.carrier
    topology := b.topology
    charts := b.charts
    embedding := graphAmbientIndexEquiv ∘ b.embedding }

/-- Reindexing changes no geometric graph support. -/
theorem graphBranesOnFin_support {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Floer.V2.Label) :
    (graphBranesOnFin G φ a).support = graphLabelsOnFin G a := by
  change range (graphAmbientIndexEquiv ∘ (graphBranes G φ a).embedding) =
    graphAmbientIndexEquiv '' Floer.V2.graphLabels G a
  rw [Set.range_comp, ← graphBranes_support G φ a]
  rfl

/-- Compact smooth embeddings persist in the common finite-coordinate convention. -/
theorem graphBranesOnFin_embedded {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Floer.V2.Label) :
    ContMDiff (graphBranesOnFin G φ a).model
      (Floer.sphereProductModel (Fin (Fintype.card (Dart E)))) ∞
      (graphBranesOnFin G φ a).embedding ∧
      Topology.IsEmbedding (graphBranesOnFin G φ a).embedding ∧
      IsCompact (graphBranesOnFin G φ a).support := by
  have h := graphBranes_embedded G φ a
  refine ⟨?_, graphAmbientIndexEquiv.isEmbedding.comp h.2.1, ?_⟩
  · change ContMDiff (graphBranes G φ a).model
      (Floer.sphereProductModel (Fin (Fintype.card (Dart E)))) ∞
      (graphAmbientIndexEquiv ∘ (graphBranes G φ a).embedding)
    apply contMDiff_pi_iff.mpr
    intro i
    simpa [graphAmbientIndexEquiv, Homeomorph.piCongrLeft_apply, Function.comp_def] using
      (contMDiff_apply (i := (Fintype.equivFin (Dart E)).symm i)).comp h.1
  · change IsCompact (range (graphAmbientIndexEquiv ∘ (graphBranes G φ a).embedding))
    rw [Set.range_comp]
    exact h.2.2.image graphAmbientIndexEquiv.continuous

end JainFirst.NativeInterface.V2
