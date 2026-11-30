module

public import JainFirst.Floer.V6.Native
public import JainFirst.Floer.V5.Cards.ClassInvariant
import all JainFirst.Floer.V6.Native
import all JainFirst.Floer.V5.Cards.ClassInvariant
import all JainFirst.RelativeEvaluation

import all JainFirst.Floer.V6.Geometry

/-!
# Class invariance for the double-tilt node model

Reuse the existing chain-level component reparametrization theorem on the actual
V6 supports. Every pure flow now has the same full label on both sides, so its
relative polygon class is zero. No analytic or compactification premise is used.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V6

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : DoubleTilt E} (D : Geometry G g)
  (K : V5_1.InteriorHamiltonians (E := E))
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))

omit [Fintype V] in
private theorem flowClass_of_eq (X Y : Option V2.Label)
    (p : C(ChordInterval, Dart E → UnitSphere)) (hxy : X = Y)
    (hp : ∀ t, p t ∈ labels G g X ∩ labels G g Y) :
    flowClass X Y p hp = 0 := by
  subst Y
  simp [flowClass, PolygonClass.ofChains]

/-- Actual componentwise marked conformal changes preserve the sum of the disc and flow
classes of a tree. Unused paths and off-interval trajectory extensions have no effect. -/
theorem treeClass_eq_of_reparametrization {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u v : TreeConfiguration D K φ F X x z) (h : treeReparametrized D K φ F u v) :
    treeClass D K φ F u = treeClass D K φ F v := by
  rcases u with ⟨⟨S, du, mu, pu, tu, lu⟩, hu⟩
  rcases v with ⟨⟨T, dv, mv, pv, tv, lv⟩, hv⟩
  dsimp only [treeReparametrized] at h
  obtain ⟨hST, hcomp, hpath⟩ := h
  subst T
  simp only [Equiv.cast_refl, Equiv.refl_apply] at hcomp hpath
  have hus := hu
  have hvs := hv
  dsimp only [IsTreedSolution] at hus hvs
  unfold treeClass
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    obtain ⟨f, hf, hm⟩ := hcomp a
    change componentClass (labels G g)
      (FloerGeometry.sideLabels (X ∘ S.position a)) (du a) (mu a) (hus.2.1 a) =
      componentClass (labels G g)
        (FloerGeometry.sideLabels (X ∘ S.position a)) (dv a) (mv a) (hvs.2.1 a)
    exact componentClass_eq_of_reparametrization _ _ _ _ _ _ _ _ f
      (fun i ↦ hf i i rfl) hm
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hp : S.Used p
    · simp only [hp, ↓reduceIte]
      have heq := (hpath p hp).1
      simp only [heq]
    · simp only [hp, ↓reduceIte]

/-- Class invariance holds for every double-tilt treed-disc geometry and every
choice of native flow fields, with no additional hypotheses. -/
theorem classInvariant : ClassInvariant D K φ F := by
  intro n X x z u v h
  cases n with
  | zero => exact treeClass_eq_of_reparametrization D K φ F u v h
  | succ n =>
    cases n with
    | zero =>
      cases u with
      | inl u =>
        cases v with
        | inl v => exact treeClass_eq_of_reparametrization D K φ F u v h
        | inr v => exact h.elim
      | inr u =>
        cases v with
        | inl v => exact h.elim
        | inr v =>
          have hxy : X 0 = X 1 := by simpa using u.property.1
          dsimp only [nativeClass]
          rw [flowClass_of_eq _ _ _ hxy, flowClass_of_eq _ _ _ hxy]
    | succ n => exact treeClass_eq_of_reparametrization D K φ F u v h

/-- The native setoid is exactly the equivalence closure of geometric reparametrization;
its class condition cannot split an orbit. -/
theorem nativeSetoid_eq_eqvGen (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    nativeSetoid D K φ F n X x z =
      Relation.EqvGen.setoid (nativeReparametrized D K φ F n X x z) := by
  apply Setoid.ext
  intro u v
  change (Relation.EqvGen (nativeReparametrized D K φ F n X x z) u v ∧
    nativeClass D K φ F n X x z u = nativeClass D K φ F n X x z v) ↔ _
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    induction h with
    | rel u v h => exact classInvariant D K φ F n X x z u v h
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end JainFirst.Floer.V6
