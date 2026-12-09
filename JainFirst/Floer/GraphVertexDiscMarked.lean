module

public import JainFirst.Floer.GraphVertexDiscClass
public import JainFirst.Floer.V4.Cards.PotentialArea
public import JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.V4.Cards.PotentialVertexModuli
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.Floer.Disc

/-!
# Actual marked discs in a finite graph vertex class

The graph, its incidence numbering, and one integral inclusion class are
fixed. At every point of the original vertex brane we insert the continuously
chosen actual round trine disc in the active vertex and keep every other
vertex constant at that point. The pair-homotopy theorem retains the entire
integral relative class as the point varies.

The resulting section is continuous in the original compact-open map-and-mark
topology. Its mark, physical closed map and evaluation are retained literally.
Conversely, an arbitrary disc in this same class has constant inactive
vertices, by the already proved actual area/zero-Maslov comparison.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.NativeInterface.V2
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The full original relative class obtained by inserting one diagonal trine
disc and fixing all other darts at the displayed base point. -/
abbrev graphVertexDiscClass (v : V) (i : Fin 3) (p₀ : G.vertexConstraint) :
    DiscClass G.vertexConstraint :=
  TopPair.singularHomologyMap (G.vertexBraneFactor φ v p₀) Zₘ 2 (trineDiagonalBasis i)

/-- Changing the complementary point changes no integral inclusion class. -/
theorem graphVertexDiscClass_eq (v : V) (i : Fin 3) (p₀ p₁ : G.vertexConstraint) :
    graphVertexDiscClass G φ v i p₀ = graphVertexDiscClass G φ v i p₁ := by
  exact ConcreteCategory.congr_hom (G.vertexBraneFactor_homologyMap_eq φ v p₀ p₁)
    (trineDiagonalBasis i)

/-- The same class has Maslov value two for the existing vertex pairing. -/
theorem graphVertexDiscClass_maslov (v : V) (i : Fin 3) (p₀ : G.vertexConstraint) :
    vertexMaslov G φ (graphVertexDiscClass G φ v i p₀) = 2 := by
  rw [graphVertexDiscClass, vertexMaslov_insertedClass]
  exact trineRelativeMaslov_diagonalBasis i

omit [Fintype V] in
/-- The actual active-vertex evaluation varies continuously with the original
point of the full graph brane. -/
theorem continuous_graphVertexEvaluationPoint (v : V) :
    Continuous (fun p : G.vertexConstraint ↦ vertexEvaluationPoint G φ p v) := by
  exact (((continuous_apply (φ v 0).val).comp continuous_subtype_val).prodMk
    (((continuous_apply (φ v 1).val).comp continuous_subtype_val).prodMk
      ((continuous_apply (φ v 2).val).comp continuous_subtype_val))).subtype_mk _

/-- A continuous family of actual marked representatives in one fixed full
graph class, with the original prescribed boundary value. -/
def graphVertexClassMarkedSection (v : V) (i : Fin 3) (p₀ p : G.vertexConstraint) :
    MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀) where
  map := vertexHolomorphicInsertion G φ v p
    (triangleClassMarkedSection i (vertexEvaluationPoint G φ p v)).map
  class_eq := (vertexDiscInsertion_relClass G φ v p
    (triangleClassMarkedSection i (vertexEvaluationPoint G φ p v)).map.val).trans
      ((congrArg (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2)
        (triangleClassMarkedSection i (vertexEvaluationPoint G φ p v)).class_eq).trans
          (graphVertexDiscClass_eq G φ v i p p₀))
  mark := (triangleClassMarkedSection i (vertexEvaluationPoint G φ p v)).mark

private theorem graphVertexClassMarkedSection_map_private (v : V) (i : Fin 3)
    (p₀ p : G.vertexConstraint) (z : ℂ) :
    (graphVertexClassMarkedSection G φ v i p₀ p).map.val z =
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p))
        ((triangleClassMarkedSection i (vertexEvaluationPoint G φ p v)).map.val z) := rfl

/-- The representative is the literal graph inclusion of the same selected
trine disc, with every other dart fixed at the actual evaluation point. -/
theorem graphVertexClassMarkedSection_map (v : V) (i : Fin 3)
    (p₀ p : G.vertexConstraint) (z : ℂ) :
    (graphVertexClassMarkedSection G φ v i p₀ p).map.val z =
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p))
        ((triangleClassMarkedSection i (vertexEvaluationPoint G φ p v)).map.val z) :=
  graphVertexClassMarkedSection_map_private G φ v i p₀ p z

/-- The same physical representative has its mark exactly at one. -/
@[simp] theorem graphVertexClassMarkedSection_mark (v : V) (i : Fin 3)
    (p₀ p : G.vertexConstraint) :
    ((graphVertexClassMarkedSection G φ v i p₀ p).mark 0 : ℂ) = 1 :=
  triangleClassMarkedSection_mark i _

/-- The evaluation is the original point of the full graph vertex brane. -/
@[simp] theorem graphVertexClassMarkedSection_eval (v : V) (i : Fin 3)
    (p₀ p : G.vertexConstraint) :
    (graphVertexClassMarkedSection G φ v i p₀ p).map.val.eval
      ((graphVertexClassMarkedSection G φ v i p₀ p).mark 0) = p :=
  vertexDiscInsertion_eval G φ v p _ _ (triangleClassMarkedSection_eval i _)

/-- The actual representative section is continuous for the original
compact-open map-and-mark topology, before passing to the quotient. -/
theorem continuous_graphVertexClassMarkedSection (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint) :
    Continuous (graphVertexClassMarkedSection G φ v i p₀) := by
  let c := fun p : G.vertexConstraint ↦
    triangleClassMarkedSection i (vertexEvaluationPoint G φ p v)
  have hc : Continuous c :=
    (continuous_triangleClassMarkedSection i).comp (continuous_graphVertexEvaluationPoint G φ v)
  have hm : Continuous (fun p : G.vertexConstraint ↦ ((c p).map.val.closedMap, (c p).mark.toFun)) :=
    continuous_induced_dom.comp hc
  apply continuous_induced_rng.2
  apply Continuous.prodMk _ hm.snd
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : G.vertexConstraint × closedDisc ↦
    (TopPair.Hom.fst (G.vertexBraneFactor φ v x.1)) ((c x.1).map.val x.2))
  exact (G.continuous_vertexBraneFactor_uncurry φ v).comp
    (continuous_fst.prodMk
      (continuous_eval.comp ((hm.fst.comp continuous_fst).prodMk continuous_snd)))

/-- Project any original marked representative in this full class to its
actual moving trine factor; no change of source mark is made. -/
def graphVertexMarkedProjection (v : V) (i : Fin 3) (p₀ : G.vertexConstraint)
    (u : MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀)) :
    MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i) where
  map := vertexHolomorphicProjection G φ v u.map
  class_eq := (vertexDiscProjection_relClass G φ v u.map.val).trans
    ((congrArg (TopPair.singularHomologyMap (vertexProjection G φ v) Zₘ 2)
      u.class_eq).trans (vertexProjection_insertedClass G φ v p₀ (trineDiagonalBasis i)))
  mark := u.mark

omit [Fintype V] in
/-- The inactive components of an arbitrary representative in the chosen
class are constant on the entire original closed disc. This uses actual
holomorphic area positivity, not an input constancy condition. -/
theorem graphVertexMarked_inactive_constant (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀)) (w : V) (hw : w ≠ v) :
    ¬ (vertexDiscProjection G φ w u.map.val).Nonconstant := by
  apply (triangleProduct_maslov_zero_iff_constant (vertexHolomorphicProjection G φ w u.map)).1
  change trineRelativeMaslov (vertexDiscProjection G φ w u.map.val).relClass = 0
  rw [vertexDiscProjection_relClass, u.class_eq,
    vertexProjection_insertedClass_other G φ v w hw p₀, map_zero]

omit [Fintype V] in
/-- The original physical closed map is recovered from its actual active
factor and its own marked boundary value. -/
theorem graphVertexMarked_reconstruct (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀)) :
    EqOn u.map.val
      (vertexDiscInsertion G φ v (u.map.val.eval (u.mark 0))
        (vertexDiscProjection G φ v u.map.val)) closedDisc :=
  reconstruct_disc G φ v _ u.map.val (u.mark 0) rfl
    (graphVertexMarked_inactive_constant G φ v i p₀ u)

end JainFirst.Floer.V4
