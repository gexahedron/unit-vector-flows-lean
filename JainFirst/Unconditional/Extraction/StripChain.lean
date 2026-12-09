module

public import JainFirst.Unconditional.Extraction.PositiveFaceBuildings
public import JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Floer.UnaryStripTransport

/-!
# Gate 3, package G3-E1c: the full building of a chain of broken strips

A no-concentration limit of unary configurations is a chain of `N + 1` unary levels joined at
`N` intermediate chords. Level `i` runs from the chord `y (i+1)` to the chord `y i`; level `0`
carries the original output `y 0` and level `N` the original input `y (N+1)`. This file builds
the literal full building of such a chain on every geometry:

* `stripChainData`: components `.main 1 ![a,b] (y (i+1)) (y i) …` (the levels), parent of
  edge `e` is level `e`, child is level `e + 1`, link `.breaking 1 0` (input end of the upper
  level against output end of the lower level);
* `stripChainData_valid`: `FullBuildingData.Valid`, from the G3-F1 input
  `UnaryComponentStable D J` only;
* `stripChainBuilding_energy`, `stripChainBuilding_class`: energy and class are the sums over
  the levels.

For `N = 1` this is the two-level building of a broken-strip face.
-/

@[expose] public noncomputable section

open Function Set TauCeti JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {a b : O}

/-- The levels of a chain: level `i` is a unary configuration from `y (i+1)` to `y i`. -/
abbrev ChainLevels {N : ℕ} (y : Fin (N + 2) → D.Generators a b) :=
  ∀ i : Fin (N + 1), D.Configurations ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc)

/-- The parametrized full building of a chain of unary levels. -/
def stripChainData {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y) :
    FullBuildingData D J where
  edges := N
  component i := configComponent D J (v i)
  parent e := e.castSucc
  link _ := .breaking 1 0

variable {D J}

theorem stripChain_ends {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (i : Fin (N + 1)) :
    ((stripChainData D J y v).component i).ends D J = [(y i.castSucc).val, (y i.succ).val] := by
  rfl

theorem stripChain_endPoint {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (i : Fin (N + 1)) (k : ℕ) :
    ((stripChainData D J y v).component i).endPoint D J k =
      if h : k < 2 then some ((v i).val.1.puncture ⟨k, h⟩ : OnePoint ℂ) else none := by
  rfl

theorem stripChain_link {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (e : Fin N) : (stripChainData D J y v).link e = .breaking 1 0 := rfl

theorem stripChain_parent {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (e : Fin N) : (stripChainData D J y v).parent e = e.castSucc := rfl

/-- The two punctures of a unary domain are distinct points of the sphere. -/
theorem unary_puncture_coe_ne (d : PolygonDomain 1) :
    ((d.puncture 0 : ℂ) : OnePoint ℂ) ≠ (d.puncture 1 : OnePoint ℂ) := fun h ↦
  UnaryStrip.punctures_distinct d (OnePoint.coe_injective h).symm

/-- The flags at the vertex `w` contributed by the edge `e`. -/
private def chainBlock {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (w : Fin (N + 1)) (e : Fin N) : List (OnePoint ℂ) :=
  (if e.castSucc = w then [((v w).val.1.puncture 1 : OnePoint ℂ)] else []) ++
    (if e.succ = w then [((v w).val.1.puncture 0 : OnePoint ℂ)] else [])

private theorem graphFlags_stripChain {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y) (w : Fin (N + 1)) :
    graphFlags (stripChainData D J y v).parent Fin.succ (stripChainData D J y v).link
      (fun v' ↦ ((stripChainData D J y v).component v').endPoint D J) w =
    (List.ofFn (chainBlock y v w)).flatten := by
  unfold graphFlags
  congr 2
  funext e
  simp only [stripChain_link, stripChain_parent, chainBlock]
  by_cases h1 : e.castSucc = w <;> by_cases h2 : e.succ = w
  · exact absurd (h1.trans h2.symm) (Fin.castSucc_lt_succ).ne
  · subst h1
    simp only [ite_true, h2, ite_false]
    rfl
  · subst h2
    simp only [ite_true, h1, ite_false]
    rfl
  · simp only [h1, h2, ite_false]

private theorem mem_chainBlock {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y) (w : Fin (N + 1)) (e : Fin N) {p : OnePoint ℂ}
    (hp : p ∈ chainBlock y v w e) :
    (e.castSucc = w ∧ p = ((v w).val.1.puncture 1 : OnePoint ℂ)) ∨
      (e.succ = w ∧ p = ((v w).val.1.puncture 0 : OnePoint ℂ)) := by
  unfold chainBlock at hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · split_ifs at hp with h
    · exact Or.inl ⟨h, List.mem_singleton.1 hp⟩
    · simp at hp
  · split_ifs at hp with h
    · exact Or.inr ⟨h, List.mem_singleton.1 hp⟩
    · simp at hp

/-- The chain building is valid, given only the G3-F1 input for unary levels. -/
theorem stripChainData_valid (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y) :
    (stripChainData D J y v).Valid D J := by
  have hflags (w : Fin (N + 1)) :
      graphFlags (stripChainData D J y v).parent Fin.succ (stripChainData D J y v).link
        (fun _ _ ↦ none) w = [] := by
    simp [graphFlags, stripChainData]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact Fin.castSucc_lt_succ
  · intro e
    refine ⟨Nat.one_pos, rfl, (y e.succ.castSucc).val, ?_, ?_⟩
    · rw [stripChain_ends, stripChain_parent, Fin.succ_castSucc]
      rfl
    · rw [stripChain_ends]
      rfl
  · intro w
    rw [graphFlags_stripChain, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hl
      unfold chainBlock
      by_cases h1 : e.castSucc = w <;> by_cases h2 : e.succ = w
      · exact absurd (h1.trans h2.symm) (Fin.castSucc_lt_succ).ne
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · rw [List.pairwise_ofFn]
      intro e e' hee' p hp hp'
      rcases mem_chainBlock y v w e hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        rcases mem_chainBlock y v w e' hp' with ⟨h', h''⟩ | ⟨h', h''⟩
      · exact hee'.ne (Fin.castSucc_injective _ (h.trans h'.symm))
      · exact unary_puncture_coe_ne _ h''.symm
      · exact unary_puncture_coe_ne _ h''
      · exact hee'.ne (Fin.succ_injective _ (h.trans h'.symm))
  · intro w
    rw [hflags w]
    exact (configComponent_stable D J hU Nat.one_pos (v w)).1
  · intro w hconst
    rw [hflags w]
    exact (configComponent_stable D J hU Nat.one_pos (v w)).2 hconst

variable (D J)

/-- The parametrized chain building. -/
def stripChainBuilding (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y) : ParametrizedBuilding D J :=
  ⟨stripChainData D J y v, stripChainData_valid hU y v⟩

theorem stripChainBuilding_energy (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y) :
    (stripChainBuilding D J hU y v).energy D J = ∑ i, (v i).val.2.solution.energy := rfl

theorem stripChainBuilding_class (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y) :
    (stripChainBuilding D J hU y v).class D J =
      ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i) := by
  rfl

end JainFirst.Unconditional.Extraction
