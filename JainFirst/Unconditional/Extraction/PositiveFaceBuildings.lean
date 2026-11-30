module

public import JainFirst.Unconditional.Extraction.ComponentStability
public import JainFirst.Unconditional.Extraction.BuildingAccounting
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Gate 3, package G3-F (positive faces): the full building of a broken pair

A retained positive face `⟨b, y, p, q⟩ : Floer.V2.PositiveBroken D X x z` is realized by the
two-component full building whose root is a representative of the outer rigid orbit `q`,
whose child is a representative of the inner rigid orbit `p`, joined by the chord break
`.breaking (b.start + 1) 0` at the intermediate chord `y`. This file constructs that
building on every geometry and proves:

* `positiveFaceData_valid`: validity (`FullBuildingData.Valid`), assuming only the analytic
  input `UnaryComponentStable D J` for unary pieces (finite stabilizer and nonconstancy of
  every positive-energy unary configuration; package G3-F1). Pieces of arity ≥ 2 use the
  Möbius rigidity of `ComponentStability`;
* `positiveFace_faceRealization`: the exact `FaceRealization` clause of
  `CompactificationAcceptance` for this face;
* `positiveFace_class`: its full class is `Floer.V2.positiveBrokenClass`.

Injectivity of the face map and the stationary faces are separate (STATE.md, G3-INV, G3-F).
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

/-- G3-F1 (open analytic input): every positive-energy unary configuration, as a main
component with no node mark, has finitely many actual automorphisms and a nonconstant map. -/
def UnaryComponentStable : Prop :=
  ∀ (X : Fin 2 → O) (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (u : D.Configurations X x z),
    let c : BuildingComponent D J := .main 1 X x z u.val.1 u.val.2
    Finite (ComponentAutomorphisms (c.source D J) (c.map D J) (c.side D J) (c.endPoint D J)
      [] (c.oneForm D J) (c.structure D J)) ∧
    ¬ ∃ y, ∀ w ∈ c.source D J, c.map D J w = y

/-- The chosen configuration representing a native moduli point. -/
def orbitRep {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} (q : D.Moduli X x z) : D.Configurations X x z :=
  Quotient.out (s := D.configurationSetoid X x z) q

theorem moduliPoint_orbitRep {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} (q : D.Moduli X x z) :
    moduliPoint D X x z (orbitRep D q) = q := by
  unfold moduliPoint orbitRep
  exact Quotient.out_eq (s := D.configurationSetoid X x z) q

/-- The main component of a configuration. -/
abbrev configComponent {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} (u : D.Configurations X x z) :
    BuildingComponent D J :=
  .main n X x z u.val.1 u.val.2

/-- A main component made from a configuration, with no node marks, has a finite stabilizer
and satisfies the stability inequality. -/
theorem configComponent_stable (hU : UnaryComponentStable D J) {n : ℕ} (hn : 0 < n)
    {X : Fin (n + 1) → O} {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} (u : D.Configurations X x z) :
    let c := configComponent D J u
    Finite (ComponentAutomorphisms (c.source D J) (c.map D J) (c.side D J) (c.endPoint D J)
      [] (c.oneForm D J) (c.structure D J)) ∧
    ((∃ y, ∀ w ∈ c.source D J, c.map D J w = y) →
      c.stabilityThreshold D J ≤ (c.ends D J).length + specialPointCount (c.boundary D J) []) := by
  intro c
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    obtain ⟨hfin, hnc⟩ := hU X x z u
    exact ⟨hfin, fun hconst ↦ (hnc hconst).elim⟩
  · refine ⟨finite_main_automorphisms D J h X x z u.val.1 u.val.2 [], fun _ ↦ ?_⟩
    simp only [c, configComponent, BuildingComponent.stabilityThreshold,
      BuildingComponent.ends, List.length_ofFn]
    omega

variable {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The parametrized two-component building of a positive face. -/
def positiveFaceData (f : Floer.V2.PositiveBroken D X x z) : FullBuildingData D J where
  edges := 1
  component := ![configComponent D J (orbitRep D f.2.2.2.val.val),
    configComponent D J (orbitRep D f.2.2.1.val.val)]
  parent := fun _ ↦ 0
  link := fun _ ↦ .breaking (f.1.start + 1) 0

/-- The intermediate chord sits at end `b.start + 1` of the outer tuple. -/
theorem outer_endPaths_start (b : AInfinityBlock n)
    (y : D.Generators (b.innerPath X 0) (b.innerPath X (Fin.last b.length))) :
    D.endPaths (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z)
      ⟨b.start + 1, by simp only [AInfinityBlock.outerArity]; omega⟩ = y.val := by
  have h := congrFun (AInfinityBlock.map_replaceTuple (H := D.Generators) b X
    (fun A B (c : D.Generators A B) ↦ (c.val : C(ChordInterval, M))) x y)
    ⟨b.start, by simp only [AInfinityBlock.outerArity]; omega⟩
  change (b.replaceTuple X x y ⟨b.start, _⟩).val = y.val
  exact h.trans (by simp [AInfinityBlock.replaceInputs])

theorem positiveFaceData_valid (hU : UnaryComponentStable D J)
    (f : Floer.V2.PositiveBroken D X x z) :
    (positiveFaceData D J X x z f).Valid D J := by
  obtain ⟨b, y, p, q⟩ := f
  have hin : 0 < b.length := Nat.pos_of_ne_zero p.property
  have hout : 0 < b.outerArity := by simp only [AInfinityBlock.outerArity]; omega
  have hflags (v : Fin 2) :
      graphFlags (positiveFaceData D J X x z ⟨b, y, p, q⟩).parent Fin.succ
        (positiveFaceData D J X x z ⟨b, y, p, q⟩).link (fun _ _ ↦ none) v = [] := by
    fin_cases v <;> simp [graphFlags, positiveFaceData]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    fin_cases e
    simp [positiveFaceData]
  · intro e
    fin_cases e
    refine ⟨Nat.succ_pos _, rfl, y.val, ?_, ?_⟩
    · have hk : b.start + 1 < (List.ofFn (D.endPaths (b.outerPath X) (b.replaceTuple X x y)
          (b.outerOutput X z))).length := by
        simp only [List.length_ofFn, AInfinityBlock.outerArity]
        omega
      change (List.ofFn (D.endPaths (b.outerPath X) (b.replaceTuple X x y)
        (b.outerOutput X z)))[b.start + 1]? = some y.val
      rw [List.getElem?_eq_getElem hk, List.getElem_ofFn]
      exact congrArg some (outer_endPaths_start D X x z b y)
    · simp [positiveFaceData, configComponent, BuildingComponent.ends,
        FloerGeometry.endPaths]
  · intro v
    fin_cases v <;>
      simp [graphFlags, positiveFaceData, BuildingComponent.endPoint]
  · intro v
    rw [hflags v]
    fin_cases v
    · exact (configComponent_stable D J hU hout (orbitRep D q.val.val)).1
    · exact (configComponent_stable D J hU hin (orbitRep D p.val.val)).1
  · intro v hconst
    rw [hflags v]
    fin_cases v
    · exact (configComponent_stable D J hU hout (orbitRep D q.val.val)).2 hconst
    · exact (configComponent_stable D J hU hin (orbitRep D p.val.val)).2 hconst

/-- The full building of a positive face. -/
def positiveFaceBuilding (hU : UnaryComponentStable D J) (f : Floer.V2.PositiveBroken D X x z) :
    FullBuilding D J :=
  Quotient.mk (buildingSetoid D J) ⟨positiveFaceData D J X x z f, positiveFaceData_valid D J X x z hU f⟩

variable (μ : ∀ a, DiscClass (L a) → ℤ)

/-- The positive face building satisfies the exact `FaceRealization` clause. -/
theorem positiveFace_faceRealization (hU : UnaryComponentStable D J)
    (f : Floer.V2.PositiveBroken D X x z) :
    FaceRealization D J μ X x z (Sum.inl f) (positiveFaceBuilding D J X x z hU f) := by
  refine ⟨_, rfl, rfl, 1, 0, (show (1 : Fin 2) ≠ 0 by decide), ?_, ?_⟩
  · exact ⟨orbitRep D f.2.2.1.val.val, moduliPoint_orbitRep D _, rfl⟩
  · exact ⟨orbitRep D f.2.2.2.val.val, moduliPoint_orbitRep D _, rfl⟩

/-- The configuration class of the chosen representative is the class of the orbit. -/
theorem configurationClass_orbitRep {m : ℕ} {Y : Fin (m + 1) → O}
    {y : ∀ i : Fin m, D.Generators (Y i.castSucc) (Y i.succ)}
    {w : D.Generators (Y 0) (Y (Fin.last m))} (q : D.Moduli Y y w) :
    D.configurationClass Y y w (orbitRep D q) = D.moduliClass Y y w q := by
  conv_rhs => rw [← moduliPoint_orbitRep D q]
  unfold moduliPoint
  rfl

/-- The integral class of the positive face building is the class of the broken pair. -/
theorem positiveFace_class (hU : UnaryComponentStable D J) (f : Floer.V2.PositiveBroken D X x z) :
    (positiveFaceBuilding D J X x z hU f).class D J = Floer.V2.positiveBrokenClass D X x z f := by
  rw [positiveFaceBuilding, fullBuilding_class_mk]
  change (∑ v : Fin 2, ((positiveFaceData D J X x z f).component v).class D J) = _
  rw [Fin.sum_univ_two, add_comm]
  exact congrArg₂ (· + ·) (configurationClass_orbitRep D f.2.2.1.val.val)
    (configurationClass_orbitRep D f.2.2.2.val.val)

end JainFirst.Unconditional.Extraction
