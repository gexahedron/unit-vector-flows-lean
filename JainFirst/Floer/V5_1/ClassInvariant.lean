module

public import JainFirst.Floer.V5_1.Native
public import JainFirst.Floer.V5.Cards.ClassInvariant
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.Cards.ClassInvariant

/-!
# Class invariance after adding interior K

The new V5 chain theorem uses only continuous component maps and labelled flow paths.
Its proof applies verbatim to the K-native configurations; the CR equation is irrelevant.
Pure translation is exactly the original V5 relation. No new analytic hypothesis is used.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5_1

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E))
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))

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
    change componentClass (decoratedLabels G g)
      (FloerGeometry.sideLabels (X ∘ S.position a)) (du a) (mu a) (hus.2.1 a) =
      componentClass (decoratedLabels G g)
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

/-- The V5 class-invariance card holds for every hybrid treed-disc geometry and every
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
        | inr v => exact flowClass_eq_of_pure_translation D φ F _ _ _ _ u v h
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

end JainFirst.Floer.V5_1
