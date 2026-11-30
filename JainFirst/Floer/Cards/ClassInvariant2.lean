module

public import JainFirst.Floer.Cards.ClassInvariant2Comparison
public import JainFirst.Floer.Cards.ClassInvariantExtension
import all JainFirst.Floer.GeometricCounts

/-!
# Class invariance from an affine compactified change of source

The labelled chain comparison is discharged by the exactness of the cone of the disc and
its contractible sides. The remaining hypothesis is geometric: construct a continuous
extension of the punctured change of source, affine on each end interval and preserving the
corresponding closed side. This file states that hypothesis explicitly and does not claim an
unconditional proof of `FloerGeometry.ClassInvariant`.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}
  {D : PolygonData d form} {D' : PolygonData e form}

/-- The polygon class is invariant under a marked reparametrization admitting a continuous
compactified extension affine on end intervals and preserving corresponding labelled sides.
The existence of that extension is an explicit open geometric premise. -/
theorem FilledPolygon.polygonClassWithLabels_eq_of_affine_extension
    {P : PolygonExpansion D} {Q : PolygonExpansion D'}
    (A : O → Set M) (label : Fin (n + 1) → O)
    {chord : Fin (n + 1) → C(ChordInterval, M)}
    (u : FilledPolygon P (A ∘ label) chord) (v : FilledPolygon Q (A ∘ label) chord)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (huv : EqOn u.solution.toFun (v.solution.toFun ∘ f.toFun) d.surface)
    (φ : C(closedDisc, closedDisc))
    (hφ : ∀ z : d.surface, φ (P.embed z) = Q.embed (f.surfaceHomeomorph hf z))
    (hside : ∀ i t, φ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i)
    (hend : ∀ i t, φ (boundaryInclusion (boundaryArc (P.beginAngle i) (P.endAngle i) t)) =
      boundaryInclusion (boundaryArc (Q.beginAngle i) (Q.endAngle i) t)) :
    u.polygonClassWithLabels A label = v.polygonClassWithLabels A label := by
  exact u.polygonClassWithLabels_eq_of_sourceChange A label v φ hside hend
    (u.map_eq_comp_of_reparametrization v f hf huv φ hφ)

namespace FloerGeometry

/-- An explicit geometric extension premise suffices for `ClassInvariant`. It quantifies
only over marked domains, their end expansions and disc automorphisms. No chain identity,
homotopy invariance or equality of polygon classes is assumed. -/
theorem classInvariant_of_affine_extensions {L : O → Set M}
    (G : FloerGeometry (form := form) L)
    (hExt : ∀ n (X : Fin (n + 1) → O) (d e : PolygonDomain n)
      (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i),
      ∃ φ : C(closedDisc, closedDisc),
        (∀ z : d.surface, φ ((G.expand n X d).embed z) =
          (G.expand n X e).embed (f.surfaceHomeomorph hf z)) ∧
        (∀ i t, φ (boundaryInclusion ((G.expand n X d).sideArc i t)) ∈
          (G.expand n X e).sideSet i) ∧
        (∀ i t, φ (boundaryInclusion (boundaryArc
          ((G.expand n X d).beginAngle i) ((G.expand n X d).endAngle i) t)) =
            boundaryInclusion (boundaryArc
              ((G.expand n X e).beginAngle i) ((G.expand n X e).endAngle i) t))) :
    G.ClassInvariant := by
  intro n X x z u v h
  obtain ⟨f, hf, huv⟩ := h
  obtain ⟨φ, hφ, hside, hend⟩ := hExt n X u.val.1 v.val.1 f hf
  exact congrArg (fun c ↦ c - outputReversalClass L z.val)
    (u.val.2.polygonClassWithLabels_eq_of_affine_extension L (sideLabels X) v.val.2
      f hf huv φ hφ hside hend)

end FloerGeometry

end JainFirst.Floer
