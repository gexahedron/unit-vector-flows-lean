module

public import JainFirst.Floer.GraphVertexDiscEvaluation
public import JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.GraphVertexDiscEvaluation
import all JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.GraphVertexDiscMarked
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.V4.Cards.PotentialVertexModuli
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The original graph-vertex quotient and its single moving factor

The homeomorphism constructed here separates the actual moving trine
conformal orbit from the literal inactive trine points.  Its inverse
retains an arbitrary representative of that same moving orbit, its
source mark and its whole integral inclusion class.  It is consequently
suitable for assembling completed zero charts, without choosing a new
normalized disc by its evaluation point.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Read the actual trine point at every original graph vertex. -/
def graphVertexNativeBoundaryHomeomorph : G.vertexConstraint ≃ₜ (V → TrineLevel) :=
  ((isEmbedding_vertexBraneParam G φ).toHomeomorph.trans
    (Homeomorph.setCongr (range_vertexBraneParam G φ))).symm

private theorem boundaryHomeomorph_symm_val (p : V → TrineLevel) :
    ((graphVertexNativeBoundaryHomeomorph G φ).symm p).val = vertexBraneParam G φ p := rfl

@[simp] theorem graphVertexNativeBoundaryHomeomorph_symm_val (p : V → TrineLevel) :
    ((graphVertexNativeBoundaryHomeomorph G φ).symm p).val = vertexBraneParam G φ p :=
  boundaryHomeomorph_symm_val G φ p

/-- The inverse of the actual embedding reads the original incident coordinates. -/
@[simp] theorem graphVertexNativeBoundaryHomeomorph_apply
    (p : G.vertexConstraint) (v : V) :
    graphVertexNativeBoundaryHomeomorph G φ p v = vertexEvaluationPoint G φ p v := by
  have h := congrArg Subtype.val
    ((graphVertexNativeBoundaryHomeomorph G φ).symm_apply_apply p)
  rw [graphVertexNativeBoundaryHomeomorph_symm_val] at h
  have hc (j : Fin 3) := congrFun h (φ v j).val
  simp only [vertexBraneParam_apply] at hc
  apply Subtype.ext
  change (graphVertexNativeBoundaryHomeomorph G φ p v).val =
    (p.val (φ v 0).val, p.val (φ v 1).val, p.val (φ v 2).val)
  exact Prod.ext (hc 0) (Prod.ext (hc 1) (hc 2))

variable [DecidableEq V]

/-- The actual graph conformal quotient is the moving trine quotient
times the original inactive trine points, with their original topologies. -/
def graphVertexNativeMarkedDecomposition (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint) :
    DiscModuli (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀) ≃ₜ
      (DiscModuli triangleProductStructure 1 (trineDiagonalBasis i) ×
        ({w : V // w ≠ v} → TrineLevel)) :=
  (graphVertexClassEvaluationHomeomorph G φ v i p₀).trans
    ((graphVertexNativeBoundaryHomeomorph G φ).trans
      ((Homeomorph.piSplitAt v (fun _ : V ↦ TrineLevel)).trans
        ((triangleClassEvaluationHomeomorph i).symm.prodCongr (Homeomorph.refl _))))

/-- The original full boundary point reconstructed from the same moving
orbit and the actual constant complementary points. -/
def graphVertexNativeMarkedPoint (v : V) (i : Fin 3)
    (q : DiscModuli triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) : G.vertexConstraint :=
  (graphVertexNativeBoundaryHomeomorph G φ).symm
    ((Homeomorph.piSplitAt v (fun _ : V ↦ TrineLevel)).symm
      (DiscModuli.eval 0 q, c))

/-- Splitting the reconstructed physical point returns exactly the
chosen moving evaluation and all the chosen inactive points. -/
theorem graphVertexNativeMarkedPoint_split (v : V) (i : Fin 3)
    (q : DiscModuli triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    (Homeomorph.piSplitAt v (fun _ : V ↦ TrineLevel))
      (graphVertexNativeBoundaryHomeomorph G φ
        (graphVertexNativeMarkedPoint G φ v i q c)) = (DiscModuli.eval 0 q, c) := by
  rw [graphVertexNativeMarkedPoint, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

theorem graphVertexNativeMarkedPoint_active (v : V) (i : Fin 3)
    (q : DiscModuli triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    vertexEvaluationPoint G φ (graphVertexNativeMarkedPoint G φ v i q c) v =
      DiscModuli.eval 0 q := by
  have h := congrArg Prod.fst (graphVertexNativeMarkedPoint_split G φ v i q c)
  change graphVertexNativeBoundaryHomeomorph G φ
    (graphVertexNativeMarkedPoint G φ v i q c) v = _ at h
  rwa [graphVertexNativeBoundaryHomeomorph_apply] at h

theorem graphVertexNativeMarkedPoint_inactive (v : V) (i : Fin 3)
    (q : DiscModuli triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) (w : {w : V // w ≠ v}) :
    vertexEvaluationPoint G φ (graphVertexNativeMarkedPoint G φ v i q c) w.val = c w := by
  have h := congrArg (fun x ↦ x.2 w) (graphVertexNativeMarkedPoint_split G φ v i q c)
  change graphVertexNativeBoundaryHomeomorph G φ
    (graphVertexNativeMarkedPoint G φ v i q c) w.val = _ at h
  rwa [graphVertexNativeBoundaryHomeomorph_apply] at h

/-- Insert an arbitrary actual moving representative. The same source
mark and full original integral graph class are retained. -/
def graphVertexNativeMarkedProduct (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀) := by
  let p := graphVertexNativeMarkedPoint G φ v i (Quotient.mk _ u) c
  exact {
    map := vertexHolomorphicInsertion G φ v p u.map
    class_eq := by
      change (vertexDiscInsertion G φ v p u.map.val).relClass = _
      exact (vertexDiscInsertion_relClass G φ v p u.map.val).trans
        ((congrArg (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p)
          (ModuleCat.of ℤ ℤ) 2) u.class_eq).trans
            (graphVertexDiscClass_eq G φ v i p p₀))
    mark := u.mark }

private theorem markedProduct_mark (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    (graphVertexNativeMarkedProduct G φ v i p₀ u c).mark = u.mark := rfl

@[simp] theorem graphVertexNativeMarkedProduct_mark (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    (graphVertexNativeMarkedProduct G φ v i p₀ u c).mark = u.mark :=
  markedProduct_mark G φ v i p₀ u c

/-- The literal original full evaluation of the inserted representative. -/
theorem graphVertexNativeMarkedProduct_eval (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    DiscModuli.eval 0
      (Quotient.mk _ (graphVertexNativeMarkedProduct G φ v i p₀ u c)) =
        graphVertexNativeMarkedPoint G φ v i (Quotient.mk _ u) c := by
  exact vertexDiscInsertion_eval G φ v _ u.map.val (u.mark 0)
    (graphVertexNativeMarkedPoint_active G φ v i (Quotient.mk _ u) c).symm

/-- Decomposing that actual representative returns the same moving
conformal orbit and each same constant point. -/
theorem graphVertexNativeMarkedDecomposition_product (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    graphVertexNativeMarkedDecomposition G φ v i p₀
      (Quotient.mk _ (graphVertexNativeMarkedProduct G φ v i p₀ u c)) =
        (Quotient.mk _ u, c) := by
  change ((triangleClassEvaluationHomeomorph i).symm.prodCongr (Homeomorph.refl _))
    ((Homeomorph.piSplitAt v (fun _ : V ↦ TrineLevel))
      (graphVertexNativeBoundaryHomeomorph G φ
        (DiscModuli.eval 0 (Quotient.mk _
          (graphVertexNativeMarkedProduct G φ v i p₀ u c))))) = _
  rw [graphVertexNativeMarkedProduct_eval, graphVertexNativeMarkedPoint_split]
  exact Prod.ext ((triangleClassEvaluationHomeomorph i).symm_apply_apply
    (Quotient.mk _ u)) rfl

/-- The inverse quotient decomposition uses the given representative,
not an independently normalized replacement chosen by its evaluation. -/
theorem graphVertexNativeMarkedDecomposition_symm_rep (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) :
    (graphVertexNativeMarkedDecomposition G φ v i p₀).symm (Quotient.mk _ u, c) =
      Quotient.mk _ (graphVertexNativeMarkedProduct G φ v i p₀ u c) := by
  apply (graphVertexNativeMarkedDecomposition G φ v i p₀).injective
  rw [Homeomorph.apply_symm_apply, graphVertexNativeMarkedDecomposition_product]

/-- The exact physical map after the original incidence regrouping. -/
theorem graphVertexNativeMarkedProduct_grouped (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (c : {w : V // w ≠ v} → TrineLevel) (z : ℂ) :
    graphVertexRegroupDiffeomorph G φ
      ((graphVertexNativeMarkedProduct G φ v i p₀ u c).map.val z) =
      Function.update
        (fun w ↦ (vertexEvaluationPoint G φ
          (graphVertexNativeMarkedPoint G φ v i (Quotient.mk _ u) c) w).val)
        v (u.map.val z) :=
  graphVertexRegroup_originalInsertion G φ v _ (u.map.val z)

end JainFirst.NativeInterface.V2
