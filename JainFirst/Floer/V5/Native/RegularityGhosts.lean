module

public import JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.GeometricCounts

/-!
# Exclusion of constant mixed components in the native hybrid equation

The hypothesis is precisely V5.1's `InteriorRegularizing`, including the nonzero
antiholomorphic residual at every common boundary point. The conclusion concerns
every component of an actual native treed solution, before taking a quotient or
selecting rigid orbits. It therefore applies equally to polygon components in a
stable limiting tree. No nonconstancy or regularity hypothesis is imposed on the map.

This discharges the ghost consequence of the interior-perturbation choice in NREG.
Existence of a coherent `InteriorRegularizing` choice remains a separate obligation.
-/

public noncomputable section

open Function Set TauCeti
open scoped Manifold Topology

namespace JainFirst.Floer.V5.Native

open V5_1

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

private theorem sideLabels_surjective {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (i : Fin (n + 1)) : ∃ j, FloerGeometry.sideLabels X j = X i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact ⟨0, rfl⟩
  · exact ⟨j.succ, rfl⟩

omit [Fintype E] in
private theorem closedExtension_eq_const (u : C(closedDisc, Dart E → UnitSphere))
    (p : Dart E → UnitSphere) (h : ∀ w, u w = p) : closedExtension u = fun _ ↦ p := by
  funext z
  unfold closedExtension
  split <;> exact h _

omit [Fintype V] in
/-- A constant native component lies on every one of its actual boundary supports. -/
theorem constant_component_mem_all_labels {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label} {u : TreedMap (V := V) (E := E) X}
    (hside : TreedOnSides (G := G) (g := g) X u)
    (v : Fin (u.shape.extraVertices + 1)) (p : Dart E → UnitSphere)
    (hconst : ∀ w, u.map v w = p) :
    ∀ i, p ∈ decoratedLabels G g ((X ∘ u.shape.position v) i) := by
  intro i
  obtain ⟨j, hj⟩ := sideLabels_surjective (X ∘ u.shape.position v) i
  simpa only [hconst, hj] using hside v j 0

/-- Every native component with at least three mixed corners is nonconstant under
the exact V5.1 interior regularizing condition. This excludes ghost components too. -/
theorem mixed_component_not_constant (hK : InteriorRegularizing D K) {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z) (v : Fin (u.val.shape.extraVertices + 1))
    (hcorners : 3 ≤ Nat.card {i : Fin (u.val.shape.arity v + 1) //
      V2.decoration (cornerLeft (X ∘ u.val.shape.position v) i) ≠
        V2.decoration (cornerRight (X ∘ u.val.shape.position v) i)}) :
    ¬ ∀ a b : closedDisc, u.val.map v a = u.val.map v b := by
  intro hconst
  let p := u.val.map v ⟨0, by simp [closedDisc]⟩
  have hp : ∀ w, u.val.map v w = p := fun w ↦ hconst w _
  have hlabels := constant_component_mem_all_labels (G := G) (g := g)
    u.property.2.1 v p hp
  obtain ⟨w, hw, hne⟩ := hK.2.2 _ _ (u.val.domain v) hcorners p hlabels
  have heq := (u.property.2.2.1 v).2.1 w hw
  rw [closedExtension_eq_const (u.val.map v) p hp] at heq
  exact hne heq

/-- Nonconstancy is witnessed by two actual points of the closed component disc. -/
theorem mixed_component_has_distinct_values (hK : InteriorRegularizing D K) {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z) (v : Fin (u.val.shape.extraVertices + 1))
    (hcorners : 3 ≤ Nat.card {i : Fin (u.val.shape.arity v + 1) //
      V2.decoration (cornerLeft (X ∘ u.val.shape.position v) i) ≠
        V2.decoration (cornerRight (X ∘ u.val.shape.position v) i)}) :
    ∃ a b : closedDisc, u.val.map v a ≠ u.val.map v b := by
  simpa only [not_forall] using mixed_component_not_constant D K φ F hK u v hcorners

end JainFirst.Floer.V5.Native
