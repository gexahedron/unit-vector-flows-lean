module

public import JainFirst.Unconditional.Extraction.PositiveFaceBuildings
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts

/-!
# Gate 3, package G3-I (construction): the full building of an unbroken point

An unbroken native moduli point of positive arity is realized by the one-component full
building made from a representative configuration. This file proves, on every geometry:

* `interiorData_valid`: validity, assuming only `UnaryComponentStable D J` (G3-F1) for
  unary points; arity ≥ 2 uses Möbius rigidity;
* `interiorBuilding_class`: the class of the building is the class of the moduli point;
* `interiorMap`, `interiorMap_interiorRealization`, `interiorMap_class`: a total interior map
  for `FaceBuildings` satisfying the exact `InteriorRealization` clause and interior classes
  of `CompactificationAcceptance` in every positive arity.

`interiorMap` takes an unconstrained value in arity zero, where no clause of the consumed
acceptance constrains it; this needs `Nonempty (FullBuilding D J)`, which any interior
building of positive arity provides. Injectivity and the interior identification of the
native convergence with the moduli topology remain open (STATE.md, G3-INV and G3-I).
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

variable {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- The parametrized one-component building of a native moduli point. -/
def interiorData (q : D.Moduli X x z) : FullBuildingData D J where
  edges := 0
  component := fun _ ↦ configComponent D J (orbitRep D q)
  parent := Fin.elim0
  link := Fin.elim0

theorem interiorData_valid (hU : UnaryComponentStable D J) (hn : 0 < n) (q : D.Moduli X x z) :
    (interiorData D J q).Valid D J := by
  have hflags (v : Fin 1) : graphFlags (interiorData D J q).parent Fin.succ
      (interiorData D J q).link (fun _ _ ↦ none) v = [] := by
    simp [graphFlags, interiorData]
  refine ⟨fun e ↦ e.elim0, fun e ↦ e.elim0, ?_, ?_, ?_⟩
  · intro v
    simp [graphFlags, interiorData]
  · intro v
    rw [hflags v]
    exact (configComponent_stable D J hU hn (orbitRep D q)).1
  · intro v hconst
    rw [hflags v]
    exact (configComponent_stable D J hU hn (orbitRep D q)).2 hconst

/-- The full building of a native moduli point of positive arity. -/
def interiorBuilding (hU : UnaryComponentStable D J) (hn : 0 < n) (q : D.Moduli X x z) :
    FullBuilding D J :=
  Quotient.mk (buildingSetoid D J) ⟨interiorData D J q, interiorData_valid D J hU hn q⟩

/-- The full class of the interior building is the class of the moduli point. -/
theorem interiorBuilding_class (hU : UnaryComponentStable D J) (hn : 0 < n)
    (q : D.Moduli X x z) :
    (interiorBuilding D J hU hn q).class D J = D.moduliClass X x z q := by
  rw [interiorBuilding, fullBuilding_class_mk]
  change (∑ v : Fin 1, ((interiorData D J q).component v).class D J) = _
  rw [Fin.sum_univ_one]
  exact configurationClass_orbitRep D q

/-- A total interior map for `FaceBuildings`: the actual building in positive arity and an
unconstrained value in arity zero. -/
def interiorMap [Nonempty (FullBuilding D J)] (hU : UnaryComponentStable D J) :
    ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      D.OneDimensionalPolygons X x z B → FullBuilding D J :=
  fun n _ _ _ _ v ↦ if hn : 0 < n then interiorBuilding D J hU hn v.val.val
    else Classical.arbitrary _

theorem interiorMap_of_pos [Nonempty (FullBuilding D J)] (hU : UnaryComponentStable D J)
    (hn : 0 < n) {B : NativeInterface.RelativeClass L} (v : D.OneDimensionalPolygons X x z B) :
    interiorMap D J hU n X x z B v = interiorBuilding D J hU hn v.val.val := by
  simp [interiorMap, hn]

/-- The exact `InteriorRealization` clause, for any assignment of face buildings. -/
theorem interiorMap_interiorRealization [Nonempty (FullBuilding D J)]
    (hU : UnaryComponentStable D J) (μ : ∀ a, DiscClass (L a) → ℤ) (hn : 0 < n)
    (B : NativeInterface.RelativeClass L)
    (face : NativeInterface.CodimensionOneFaces D J μ X x z → FullBuilding D J) :
    InteriorRealization D J μ X x z B
      (Sum.elim (interiorMap D J hU n X x z B) (fun f ↦ face f.val)) := by
  intro v
  refine ⟨⟨interiorData D J v.val.val, interiorData_valid D J hU hn v.val.val⟩, ?_, rfl,
    orbitRep D v.val.val, moduliPoint_orbitRep D _, rfl⟩
  change _ = interiorMap D J hU n X x z B v
  rw [interiorMap_of_pos D J hU hn v]
  rfl

/-- Interior buildings of the class-`B` stratum have class `B`. -/
theorem interiorMap_class [Nonempty (FullBuilding D J)] (hU : UnaryComponentStable D J)
    (hn : 0 < n) {B : NativeInterface.RelativeClass L} (v : D.OneDimensionalPolygons X x z B) :
    (interiorMap D J hU n X x z B v).class D J = B := by
  rw [interiorMap_of_pos D J hU hn v, interiorBuilding_class]
  exact v.val.property

end JainFirst.Unconditional.Extraction
