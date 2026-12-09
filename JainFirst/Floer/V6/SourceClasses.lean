module

public import JainFirst.Floer.V6.Coefficients
import all JainFirst.Floer.V6.Native
import all JainFirst.Floer.V6.Coefficients
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.RelativeEvaluation

import all JainFirst.Floer.V6.Geometry

/-!
# Source support for the double-tilt class map

The V5.1 chain argument applies to the actual V6 labels: all sides and flow chains
of a source-only tree are `some`-labelled. Its assembled class lies in the literal
source-class range. This is independent of the CR equation, regularity and gluing.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V6

open V5

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : DoubleTilt E}

private def sourceSides :=
  PolygonClass.labelledMap (X := TopCat.of (Dart E → UnitSphere))
    (Y := TopCat.of (Dart E → UnitSphere)) (V5.placedLabels G g.objectPlacement) (labels G g)
    (𝟙 _) some (fun _ _ h ↦ h)

private def sourceSideRange : AddSubgroup
    ((labelledChains (TopCat.of (Dart E → UnitSphere)) (labels G g)).X 1) :=
  ((sourceSides (G := G) (g := g)).f 1).hom.toAddMonoidHom.range

private def sourceClassRange : AddSubgroup (CountClass (G := G) (g := g)) :=
  (sourceClassMap G g).range

omit [Fintype V] in
private theorem side_mem_sourceSideRange (X : V2.Label)
    (l : (Cₛ (TopCat.of (V5.placedLabels G g.objectPlacement X))).X 1) :
    PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (labels G g)
      (some X) 1 l ∈ sourceSideRange (G := G) (g := g) := by
  refine ⟨PolygonClass.side (X := TopCat.of (Dart E → UnitSphere))
    (V5.placedLabels G g.objectPlacement) X 1 l, ?_⟩
  change (sourceSides (G := G) (g := g)).f 1 _ = _
  rw [sourceSides, PolygonClass.labelledMap_side]
  congr 1
  change (SSet.chainComplexMap
    (TopCat.toSSet.map (𝟙 (TopCat.of (V5.placedLabels G g.objectPlacement X)))) Zₘ).f 1 l = l
  simp [SSet.chainComplexMap]

private theorem map_ofChains_id {A : TopCat.{0}} {ι κ : Type}
    (L : ι → Set A) (B : κ → Set A) (j : ι → κ)
    (h : ∀ i, Set.MapsTo (𝟙 A) (L i) (B (j i)))
    (c : (Cₛ A).X 2) (l : (labelledChains A L).X 1) :
    PolygonClass.map L B (𝟙 A) j h (PolygonClass.ofChains L c l) =
      PolygonClass.ofChains B c ((PolygonClass.labelledMap L B (𝟙 A) j h).f 1 l) := by
  rw [PolygonClass.map_ofChains]
  congr 1
  simp [SSet.chainComplexMap]

private theorem ofChains_mem_map_range {A : TopCat.{0}} {ι κ : Type}
    (L : ι → Set A) (B : κ → Set A) (j : ι → κ)
    (h : ∀ i, Set.MapsTo (𝟙 A) (L i) (B (j i)))
    (c : (Cₛ A).X 2) (l : (labelledChains A B).X 1)
    (hl : l ∈ ((PolygonClass.labelledMap L B (𝟙 A) j h).f 1).hom.toAddMonoidHom.range) :
    PolygonClass.ofChains (X := A) B c l ∈
      (PolygonClass.map L B (𝟙 A) j h).hom.toAddMonoidHom.range := by
  obtain ⟨l₀, hl₀⟩ := hl
  refine ⟨PolygonClass.ofChains (X := A) L c l₀, ?_⟩
  change PolygonClass.map L B (𝟙 A) j h _ = _
  rw [map_ofChains_id]
  exact congrArg (PolygonClass.ofChains (X := A) B c) hl₀

omit [Fintype V] in
private theorem ofChains_mem_sourceClassRange
    (c : (Cₛ (TopCat.of (Dart E → UnitSphere))).X 2)
    (l : (labelledChains (TopCat.of (Dart E → UnitSphere)) (labels G g)).X 1)
    (hl : l ∈ sourceSideRange (G := G) (g := g)) :
    PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
      (labels G g) c l ∈ sourceClassRange (G := G) (g := g) := by
  exact ofChains_mem_map_range (A := TopCat.of (Dart E → UnitSphere))
    (V5.placedLabels G g.objectPlacement) (labels G g) some
    (fun _ _ h ↦ h) c l hl

omit [Fintype V] in
private theorem flowClass_mem_sourceClassRange (X Y : V2.Label)
    (p : C(ChordInterval, Dart E → UnitSphere))
    (h : ∀ t, p t ∈ labels G g (some X) ∩ labels G g (some Y)) :
    flowClass (some X) (some Y) p h ∈ sourceClassRange (G := G) (g := g) := by
  unfold flowClass
  apply ofChains_mem_sourceClassRange
  exact (sourceSideRange (G := G) (g := g)).sub_mem
    (side_mem_sourceSideRange Y _) (side_mem_sourceSideRange X _)

variable (D : Geometry G g) (K : V5_1.InteriorHamiltonians (E := E))
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

private theorem treeClass_mem_sourceClassRange {n : ℕ} (X : Fin (n + 1) → V2.Label)
    {x : ∀ i : Fin n, D.Generators (some (X i.castSucc)) (some (X i.succ))}
    {z : D.Generators (some (X 0)) (some (X (Fin.last n)))}
    (u : TreeConfiguration D K φ F (some ∘ X) x z) :
    treeClass D K φ F u ∈ sourceClassRange (G := G) (g := g) := by
  unfold treeClass
  apply (sourceClassRange (G := G) (g := g)).add_mem
  · apply AddSubgroup.sum_mem
    intro a _
    apply ofChains_mem_sourceClassRange
    apply AddSubgroup.sum_mem
    intro i _
    refine Fin.cases ?_ (fun t ↦ ?_) i <;> exact side_mem_sourceSideRange _ _
  · apply AddSubgroup.sum_mem
    intro p _
    split_ifs
    · unfold TreedShape.left TreedShape.right
      split_ifs <;> exact flowClass_mem_sourceClassRange _ _ _ _
    · exact AddSubgroup.zero_mem _

private theorem nativeClass_mem_sourceClassRange (n : ℕ)
    (X : Fin (n + 1) → V2.Label)
    (x : ∀ i : Fin n, D.Generators (some (X i.castSucc)) (some (X i.succ)))
    (z : D.Generators (some (X 0)) (some (X (Fin.last n))))
    (u : NativeConfiguration D K φ F n (some ∘ X) x z) :
    nativeClass D K φ F n (some ∘ X) x z u ∈ sourceClassRange (G := G) (g := g) := by
  cases n with
  | zero => exact treeClass_mem_sourceClassRange D K φ F X u
  | succ n => cases n with
    | zero => cases u with
      | inl u => exact treeClass_mem_sourceClassRange D K φ F X u
      | inr u => exact flowClass_mem_sourceClassRange _ _ _ u.property.2.2.2.1
    | succ n => exact treeClass_mem_sourceClassRange D K φ F X u

/-- A class-preserving native presentation assigns every source polygon a source class. -/
theorem source_relClass_mem_range (P : CountPresentation D) (hnative : NativeCounts D K φ F P)
    (n : ℕ) (X : Fin (n + 2) → V2.Label)
    (x : ∀ i : Fin (n + 1), D.Generators (some (X i.castSucc)) (some (X i.succ)))
    (z : D.Generators (some (X 0)) (some (X (Fin.last (n + 1)))))
    (u : P.rigid n (some ∘ X) x z) :
    P.relClass n (some ∘ X) x z u ∈ Set.range (sourceClassMap G g) := by
  obtain ⟨e, he⟩ := hnative.2 n (some ∘ X) x z
  rw [he u]
  change nativeModuliClass D K φ F (n + 1) (some ∘ X) x z (e u).val ∈
    sourceClassRange (G := G) (g := g)
  exact Quotient.inductionOn (e u).val
    (fun v ↦ nativeClass_mem_sourceClassRange D K φ F (n + 1) X x z v)

end JainFirst.Floer.V6
