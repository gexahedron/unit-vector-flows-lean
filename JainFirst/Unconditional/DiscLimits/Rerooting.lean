module

public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Unconditional.Extraction.PositiveFaceBuildings

/-!
# Re-rooting of two-component node buildings (a finding about the published carrier)

This module is NOT a blueprint action. It records, as compiled facts, a property of the published full
building carrier `NativeInterface.V2.FullBuilding` (`JainFirst/NativeInterface/V2/Boundary.lean`) found
while working on `face-list--disc-limits`.

The generating relation `BuildingReparametrizes` (Boundary.lean) fixes the root (`e 0 = 0`) and sends
parents to parents, so the quotient `FullBuilding` does NOT identify a building with its re-rooting.
For a two-component building joined by one node (`nodeData c₀ c₁ p q`: root `c₀`, child `c₁`, link
`.node p q`) the re-rooted data `nodeData c₁ c₀ q p` are:

1. `Valid` whenever the original data are (`nodeData_valid_swap`): every clause of
   `FullBuildingData.Valid` is symmetric for a node link, and no clause requires component `0` to be a
   main component;
2. a limit of every sequence converging to the original data, with the gauges swapped:
   `convergesAlong_swap` (all clauses of `ParametrizedConverges`, for the gauge family
   `fun v ↦ r (Fin.rev v)`, including the external-end clause with the vertices exchanged),
   `parametrizedConverges_swap`, and `fullConverges_swap` (`FullConverges u ⟦c⟧ → FullConverges u ⟦c′⟧`,
   through the compatibility of re-rooting with the generated equivalence, `eqvGen_swap`);
3. a different point of `FullBuilding` as soon as the two components have different chord-end lists
   (`mk_ne_mk_swap`): the chord ends of the root are an invariant of `buildingSetoid`
   (`rootEnds_eq_of_eqvGen`, `FullBuilding.rootEnds`).

For the minimal-disc face data of `DiscFaceBuildings` (root the stationary strip, child the disc, link
`.node q 1`) the re-rooted building `rerootedFaceBuilding` (root the disc, child the strip, link
`.node 1 q`) is valid, is a `FullConverges` limit of every sequence converging to the face building
(`fullConverges_rerootedFaceBuilding`), differs from it (`rerootedFaceBuilding_ne`), and still satisfies
the published `FaceRealization` clause of the same face (`rerootedFaceBuilding_faceRealization`): no
published clause excludes a disc root.

4. Consequences for the published predicates.
   * `not_boundaryExhaustionAcceptance` (`BoundaryExhaustionAcceptance`, Boundary.lean): false for every
     face assignment one of whose values is a two-component node building `⟦nodeData c₀ c₁ p q⟧` and no
     value of which has the chord ends of `c₁` at its root (for instance: all values have a main-component
     root and `c₁` is a disc). The clause's own existence part supplies the converging sequence.
     Consequently `not_compactificationAcceptance` and `not_compactificationFibreAcceptance` for such
     assignments (both contain `BoundaryExhaustionAcceptance` of the face map).
   * `not_gate3_and_gate4` (`FaceBuildings.Gate3Accepted`, `Gate4Accepted`,
     `JainFirst/Unconditional/Extraction/Interface.lean`): for the published assembly
     `assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)` (positive faces `positiveFaceBuilding`,
     stationary faces the face buildings of `DiscFaceBuildings`), Gate 3 and Gate 4 cannot both hold as
     soon as ONE stationary-bubble face exists; `stage_not_gate3_and_gate4`, `trine_not_gate3_and_gate4`
     for the retained geometries. So the hypotheses of `nativeCompactificationAcceptance_of_gates`
     (Interface.lean:177) cannot be discharged with these face buildings. The hypothesis `hexh` of
     `gate3Accepted_of_assembled` (FaceAssembly.lean:65) is false for this assignment whenever some
     admissible sequence converges to some stationary face building (`not_hexh`).
   * `FaceRealization` is not affected (it holds for both roots); `StableExtractionAcceptance`
     (existence of some limit) and `FullBuildingRealization` (descent of energy, class, edges) are not
     affected. `InteriorRealization` concerns one-component buildings only.
   * Positive (broken-strip) faces: the literal reversal of a positive face building, with its link
     `.breaking (start + 1) 0` read backwards as `.breaking 0 (start + 1)`, is never valid
     (`not_valid_of_breaking_zero`, `reversedPositiveFaceData_not_valid`): a breaking link needs a
     positive end index on the parent. Any other re-rooting of a broken pair must join an end `i > 0` of
     the inner level to the output end `0` of the outer level, which needs equality of those two chord
     paths (for unary pairs: input chord = output chord); that degenerate case is not analysed here.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscLimits

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscFaceBuildings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Generic

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-! ### Two components joined by one node -/

/-- Building data with two components, root `c₀` and child `c₁`, joined by the link `l`. -/
def twoLinked (c₀ c₁ : BuildingComponent D J) (l : BuildingLink) : FullBuildingData D J where
  edges := 1
  component := ![c₀, c₁]
  parent := fun _ ↦ 0
  link := fun _ ↦ l

/-- Building data with two components, root `c₀` and child `c₁`, joined by the node with flags `p`
on `c₀` and `q` on `c₁`. -/
def nodeData (c₀ c₁ : BuildingComponent D J) (p q : OnePoint ℂ) : FullBuildingData D J :=
  twoLinked D J c₀ c₁ (.node p q)

variable {D J}

/-- The components of the re-rooted data are those of the original data at the other vertex. -/
theorem nodeData_component_swap (c₀ c₁ : BuildingComponent D J) (p q : OnePoint ℂ) (v : Fin 2) :
    (nodeData D J c₁ c₀ q p).component v = (nodeData D J c₀ c₁ p q).component (Fin.rev v) := by
  fin_cases v <;> rfl

/-- The flags of the node at each vertex: `p` at the root, `q` at the child. -/
theorem graphFlags_nodeData (c₀ c₁ : BuildingComponent D J) (p q : OnePoint ℂ)
    (endPoint : Fin 2 → ℕ → Option (OnePoint ℂ)) (v : Fin 2) :
    graphFlags (nodeData D J c₀ c₁ p q).parent Fin.succ (nodeData D J c₀ c₁ p q).link endPoint v =
      ![[p], [q]] v := by
  fin_cases v <;> simp [graphFlags, nodeData, twoLinked]

/-- The node clauses at a single node, for the flags `p` at the root and `q` at the child. -/
theorem forall_node_iff (p q : OnePoint ℂ) (P : OnePoint ℂ → Prop) (v : Fin 2) :
    (∀ (e : Fin 1) (p' q' : OnePoint ℂ), BuildingLink.node p q = .node p' q' →
      ((0 : Fin 2) = v → P p') ∧ (e.succ = v → P q')) ↔ P (![p, q] v) := by
  constructor
  · intro h
    have h0 := h 0 p q rfl
    fin_cases v
    · exact h0.1 rfl
    · exact h0.2 rfl
  · intro hv e p' q' he
    obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj he
    obtain rfl : e = 0 := Subsingleton.elim _ _
    fin_cases v
    · exact ⟨fun _ ↦ hv, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ hv⟩

/-- **(1) Validity of the re-rooted data.** Every clause of `FullBuildingData.Valid` is symmetric for a
node link (parent order, the node clauses, distinct flags, finite stabilizers and stability are checked
literally); nothing in `Valid` asks component `0` to be a main component. -/
theorem nodeData_valid_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) : (nodeData D J c₁ c₀ q p).Valid D J := by
  classical
  obtain ⟨-, hnode, -, hfin, hstab⟩ := h
  have hn := hnode (0 : Fin 1)
  change p ∈ c₀.source D J ∧ q ∈ c₁.source D J ∧ c₀.map D J p = c₁.map D J q ∧
      (p ∈ c₀.boundary D J ↔ q ∈ c₁.boundary D J) ∧
      (p ∈ c₀.boundary D J → ∃ a, p ∈ c₀.side D J a ∧ q ∈ c₁.side D J a) ∧
      (∀ y, c₀.structure D J p y = c₁.structure D J q y) at hn
  obtain ⟨hp, hq, hmap, hbd, hside, hstr⟩ := hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    fin_cases e
    simp [nodeData, twoLinked]
  · intro e
    fin_cases e
    change q ∈ c₁.source D J ∧ p ∈ c₀.source D J ∧ c₁.map D J q = c₀.map D J p ∧
      (q ∈ c₁.boundary D J ↔ p ∈ c₀.boundary D J) ∧
      (q ∈ c₁.boundary D J → ∃ a, q ∈ c₁.side D J a ∧ p ∈ c₀.side D J a) ∧
      (∀ y, c₁.structure D J q y = c₀.structure D J p y)
    refine ⟨hq, hp, hmap.symm, hbd.symm, fun hq' ↦ ?_, fun y ↦ (hstr y).symm⟩
    obtain ⟨a, ha, ha'⟩ := hside (hbd.2 hq')
    exact ⟨a, ha', ha⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [graphFlags_nodeData]
      simp
    · rw [graphFlags_nodeData]
      simp
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h1 := hfin (1 : Fin 2)
      rw [graphFlags_nodeData] at h1
      rw [graphFlags_nodeData]
      exact h1
    · have h0 := hfin (0 : Fin 2)
      rw [graphFlags_nodeData] at h0
      rw [graphFlags_nodeData]
      exact h0
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h1 := hstab (1 : Fin 2)
      rw [graphFlags_nodeData] at h1
      rw [graphFlags_nodeData]
      exact h1
    · have h0 := hstab (0 : Fin 2)
      rw [graphFlags_nodeData] at h0
      rw [graphFlags_nodeData]
      exact h0

/-- The validity of the re-rooted data is equivalent to that of the original data. -/
theorem nodeData_valid_swap_iff {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ} :
    (nodeData D J c₁ c₀ q p).Valid D J ↔ (nodeData D J c₀ c₁ p q).Valid D J :=
  ⟨nodeData_valid_swap, nodeData_valid_swap⟩

/-! ### Loci, energy and class -/

/-- The building locus of a node building: the source minus the flag of the vertex. -/
theorem buildingLocus_nodeData {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (v : Fin 2) :
    buildingLocus D J ⟨nodeData D J c₀ c₁ p q, h⟩ v =
      {w | w ∈ ((nodeData D J c₀ c₁ p q).component v).source D J ∧ w ≠ ![p, q] v} := by
  ext w
  change (w ∈ ((nodeData D J c₀ c₁ p q).component v).source D J ∧
      ∀ (e : Fin 1) (p' q' : OnePoint ℂ), BuildingLink.node p q = .node p' q' →
        ((0 : Fin 2) = v → w ≠ p') ∧ (e.succ = v → w ≠ q')) ↔ _
  rw [forall_node_iff p q (fun t ↦ w ≠ t) v]
  rfl

/-- The smooth building locus of a node building: the affine source minus the flag of the vertex. -/
theorem smoothBuildingLocus_nodeData {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (v : Fin 2) :
    smoothBuildingLocus D J ⟨nodeData D J c₀ c₁ p q, h⟩ v =
      {w : ℂ | (w : OnePoint ℂ) ∈ ((nodeData D J c₀ c₁ p q).component v).source D J ∧
        (w : OnePoint ℂ) ≠ ![p, q] v} := by
  ext w
  change ((w : OnePoint ℂ) ∈ ((nodeData D J c₀ c₁ p q).component v).source D J ∧
      ∀ (e : Fin 1) (p' q' : OnePoint ℂ), BuildingLink.node p q = .node p' q' →
        ((0 : Fin 2) = v → (w : OnePoint ℂ) ≠ p') ∧ (e.succ = v → (w : OnePoint ℂ) ≠ q')) ↔ _
  rw [forall_node_iff p q (fun t ↦ (w : OnePoint ℂ) ≠ t) v]
  rfl

theorem buildingLocus_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (v : Fin 2) :
    buildingLocus D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ v =
      buildingLocus D J ⟨nodeData D J c₀ c₁ p q, h⟩ (Fin.rev v) := by
  rw [buildingLocus_nodeData, buildingLocus_nodeData]
  fin_cases v <;> rfl

theorem smoothBuildingLocus_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (v : Fin 2) :
    smoothBuildingLocus D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ v =
      smoothBuildingLocus D J ⟨nodeData D J c₀ c₁ p q, h⟩ (Fin.rev v) := by
  rw [smoothBuildingLocus_nodeData, smoothBuildingLocus_nodeData]
  fin_cases v <;> rfl

/-- The re-rooted building has the same energy. -/
theorem energy_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) :
    ParametrizedBuilding.energy D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ =
      ParametrizedBuilding.energy D J ⟨nodeData D J c₀ c₁ p q, h⟩ := by
  change ∑ v : Fin 2, (![c₁, c₀] v).energy D J = ∑ v : Fin 2, (![c₀, c₁] v).energy D J
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact add_comm _ _

/-- The re-rooted building has the same integral class. -/
theorem class_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) :
    ParametrizedBuilding.class D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ =
      ParametrizedBuilding.class D J ⟨nodeData D J c₀ c₁ p q, h⟩ := by
  change ∑ v : Fin 2, (![c₁, c₀] v).class D J = ∑ v : Fin 2, (![c₀, c₁] v).class D J
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact add_comm _ _

/-! ### (2) Convergence transfers to the re-rooted data -/

variable {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

variable (D J X x z) in
/-- **The clauses of `ParametrizedConverges` for one gauge family `r`**, copied literally from
`NativeInterface.V2.ParametrizedConverges` (Boundary.lean): `ParametrizedConverges u b` is
`∃ r, ConvergesAlong D J X x z u b r` (`parametrizedConverges_iff_convergesAlong`, by `Iff.rfl`). -/
def ConvergesAlong (u : ℕ → D.Configurations X x z) (b : ParametrizedBuilding D J)
    (r : Fin (b.val.edges + 1) → ℕ → Floer.SphereAutomorphism) : Prop :=
    (∀ v, AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((b.val.component v).map D J) (r v) (buildingLocus D J b v)) ∧
    (∀ v (K : Set (OnePoint ℂ)), IsCompact K → K ⊆ buildingLocus D J b v →
      ∀ᶠ m in atTop, MapsTo (r v m) K
        ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface)) ∧
    (∀ v, ∀ K : Set ℂ, IsCompact K →
      K ⊆ smoothBuildingLocus D J b v →
      (∀ e, ∀ p q, b.val.link e = .node p q →
        (b.val.parent e = v → p ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) ∧
        (e.succ = v → q ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K)) →
      ∀ y : M, (∀ w ∈ K, (b.val.component v).map D J (w : OnePoint ℂ) ∈
        (extChartAt I y).source) → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun m ↦ iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y ((u m).val.2.solution.toFun
              (((r v m) (w : OnePoint ℂ)).elim 0 id)))
              (smoothBuildingLocus D J b v))
          (iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y ((b.val.component v).map D J (w : OnePoint ℂ)))
              (smoothBuildingLocus D J b v))
          atTop K) ∧
    (∀ e p q, b.val.link e = .node p q →
      ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
        (∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
        MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
      (∀ K' : Set (OnePoint ℂ), IsCompact K' → K' ⊆ {p}ᶜ →
        ∀ U' ∈ 𝓝 q, ∀ᶠ m in atTop,
          MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K' U')) ∧
    (∀ v K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      ∀ᶠ m in atTop, ∀ w ∈ K,
        (r v m) (w : OnePoint ℂ) ∈
          (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface) ∧
    (∀ e i j, b.val.link e = .breaking i j →
      ∃ p q, (b.val.component (b.val.parent e)).endPoint D J i = some p ∧
        (b.val.component e.succ).endPoint D J j = some q ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
          ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
            MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {p}ᶜ →
          ∀ U ∈ 𝓝 q, ∀ᶠ m in atTop,
            MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K U)) ∧
    (∃ external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ,
      Function.Injective external ∧
      (∀ i, ((b.val.component (external i).1).ends D J)[(external i).2]? =
        some (D.endPaths X x z i)) ∧
      (∀ v i chord, ((b.val.component v).ends D J)[i]? = some chord →
        (∀ e k l, b.val.link e = .breaking k l →
          ¬ (b.val.parent e = v ∧ k = i) ∧ ¬ (e.succ = v ∧ l = i)) →
        ∃ j, external j = (v, i)) ∧
      ∀ i q, (b.val.component (external i).1).endPoint D J (external i).2 = some q →
        Tendsto (fun m ↦ (r (external i).1 m).symm
          ((u m).val.1.puncture i : OnePoint ℂ)) atTop (𝓝 q)) ∧
    (∀ v a K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      (∀ w ∈ K, (w : OnePoint ℂ) ∈ (b.val.component v).side D J a) →
      ∀ᶠ m in atTop, ∀ w ∈ K, ∃ j,
        Floer.FloerGeometry.sideLabels X j = a ∧
        (((r v m) (w : OnePoint ℂ)).elim 0 id) ∈ (u m).val.1.side j) ∧
    (∀ v, EquationConverges
      (fun m ↦ NativeInterface.oneForm (D.polygonData n X (u m).val.1))
      (fun m w ↦ ((D.polygonData n X (u m).val.1).complexStructure w).toEndomorphism)
      ((b.val.component v).oneForm D J)
      (fun w ↦ (b.val.component v).structure D J (w : OnePoint ℂ)) (r v)
      (smoothBuildingLocus D J b v)) ∧
    Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop (𝓝 (b.energy D J)) ∧
    (∀ᶠ m in atTop, D.configurationClass X x z (u m) = b.class D J)

/-- `ParametrizedConverges` is the existence of one gauge family along which the clauses hold. -/
theorem parametrizedConverges_iff_convergesAlong (u : ℕ → D.Configurations X x z)
    (b : ParametrizedBuilding D J) :
    ParametrizedConverges D J X x z u b ↔ ∃ r, ConvergesAlong D J X x z u b r :=
  Iff.rfl

/-- The components of the re-rooted parametrized building are those of the original one at the other
vertex. -/
theorem component_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (v : Fin 2) :
    (⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ : ParametrizedBuilding D J).val.component v =
      (⟨nodeData D J c₀ c₁ p q, h⟩ : ParametrizedBuilding D J).val.component (Fin.rev v) := by
  fin_cases v <;> rfl

/-- **(2) The clauses of `ParametrizedConverges` transfer to the re-rooted data with the gauges
swapped**: if they hold for the node building `nodeData c₀ c₁ p q` along `r`, they hold for
`nodeData c₁ c₀ q p` along `fun v ↦ r (Fin.rev v)` (every clause; the external ends are read at the
exchanged vertices). -/
theorem convergesAlong_swap (u : ℕ → D.Configurations X x z) {c₀ c₁ : BuildingComponent D J}
    {p q : OnePoint ℂ} (h : (nodeData D J c₀ c₁ p q).Valid D J)
    (r : Fin 2 → ℕ → Floer.SphereAutomorphism)
    (hc : ConvergesAlong D J X x z u ⟨nodeData D J c₀ c₁ p q, h⟩ r) :
    ConvergesAlong D J X x z u ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩
      (fun v ↦ r (Fin.rev v)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -, h₇, h₈, h₉, h₁₀, h₁₁⟩ := hc
  have hcomp := component_swap h
  have hloc := buildingLocus_swap h
  have hsm := smoothBuildingLocus_swap h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Map clause.
    intro v
    show AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      (((⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ : ParametrizedBuilding D J).val.component
        v).map D J) (r (Fin.rev v))
      (buildingLocus D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ v)
    rw [hcomp, hloc]
    exact h₁ (Fin.rev v)
  · -- Domain clause.
    intro v K hK hsub
    rw [hloc] at hsub
    exact h₂ (Fin.rev v) K hK hsub
  · -- Smooth clause.
    intro v K hK hsub havoid y hy k
    have hav : ∀ (e : Fin 1) (p' q' : OnePoint ℂ), BuildingLink.node p q = .node p' q' →
        ((0 : Fin 2) = Fin.rev v → p' ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) ∧
        (e.succ = Fin.rev v → q' ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) := by
      have hv := (forall_node_iff q p (fun t ↦ t ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) v).1 havoid
      refine (forall_node_iff p q (fun t ↦ t ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) _).2 ?_
      fin_cases v
      · exact hv
      · exact hv
    show TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y ((u m).val.2.solution.toFun
          (((r (Fin.rev v) m) (w : OnePoint ℂ)).elim 0 id)))
        (smoothBuildingLocus D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ v))
      (iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y
          (((⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ : ParametrizedBuilding D J).val.component
            v).map D J (w : OnePoint ℂ)))
        (smoothBuildingLocus D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ v)) atTop K
    rw [hcomp] at hy
    rw [hsm] at hsub ⊢
    rw [hcomp]
    exact h₃ (Fin.rev v) K hK hsub hav y hy k
  · -- Node collapse.
    intro e p' q' he K hK hKq
    have he0 : e = (0 : Fin 1) := Fin.eq_zero e
    subst he0
    obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj (show BuildingLink.node q p = .node p' q' from he)
    refine ⟨fun U hU ↦ ?_, fun K' hK' hK'p U' hU' ↦ ?_⟩
    · exact (h₄ (0 : Fin 1) p q rfl ∅ isCompact_empty (empty_subset _)).2 K hK hKq U hU
    · exact (h₄ (0 : Fin 1) p q rfl K' hK' hK'p).1 U' hU'
  · -- Landing clause.
    intro v K hK hsub
    rw [hsm] at hsub
    exact h₅ (Fin.rev v) K hK hsub
  · -- Breaking collapse: there is no breaking link.
    intro e i j he
    cases (show BuildingLink.node q p = .breaking i j from he)
  · -- External ends, read at the exchanged vertices.
    obtain ⟨ext, hinj, hends, hcover, hpunct⟩ := h₇
    refine ⟨fun i ↦ (Fin.rev (ext i).1, (ext i).2), ?_, ?_, ?_, ?_⟩
    · intro i j hij
      apply hinj
      simp only [Prod.mk.injEq, Fin.rev_inj] at hij
      exact Prod.ext hij.1 hij.2
    · intro i
      show (((⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ : ParametrizedBuilding D J).val.component
        (Fin.rev (ext i).1)).ends D J)[(ext i).2]? = some (D.endPaths X x z i)
      rw [hcomp, Fin.rev_rev]
      exact hends i
    · intro v i chord hv _
      rw [hcomp] at hv
      obtain ⟨j, hj⟩ := hcover (Fin.rev v) i chord hv (fun e k l he ↦ by
        cases (show BuildingLink.node p q = .breaking k l from he))
      refine ⟨j, ?_⟩
      simp only [hj, Fin.rev_rev]
    · intro i q' hq'
      change ((⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ : ParametrizedBuilding D J).val.component
        (Fin.rev (ext i).1)).endPoint D J (ext i).2 = some q' at hq'
      rw [hcomp, Fin.rev_rev] at hq'
      show Tendsto (fun m ↦ (r (Fin.rev (Fin.rev (ext i).1)) m).symm
        ((u m).val.1.puncture i : OnePoint ℂ)) atTop (𝓝 q')
      rw [Fin.rev_rev]
      exact hpunct i q' hq'
  · -- Side clause.
    intro v a K hK hsub hside
    rw [hsm] at hsub
    rw [hcomp] at hside
    exact h₈ (Fin.rev v) a K hK hsub hside
  · -- Equation clause.
    intro v
    show EquationConverges
      (fun m ↦ NativeInterface.oneForm (D.polygonData n X (u m).val.1))
      (fun m w ↦ ((D.polygonData n X (u m).val.1).complexStructure w).toEndomorphism)
      (((⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ : ParametrizedBuilding D J).val.component
        v).oneForm D J)
      (fun w ↦ ((⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ :
        ParametrizedBuilding D J).val.component v).structure D J (w : OnePoint ℂ))
      (r (Fin.rev v))
      (smoothBuildingLocus D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ v)
    rw [hcomp, hsm]
    exact h₉ (Fin.rev v)
  · -- Energy.
    rw [energy_swap h]
    exact h₁₀
  · -- Class.
    rw [class_swap h]
    exact h₁₁

/-- `ParametrizedConverges` transfers to the re-rooted data (with the swapped gauges). -/
theorem parametrizedConverges_swap (u : ℕ → D.Configurations X x z)
    {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ} (h : (nodeData D J c₀ c₁ p q).Valid D J)
    (hc : ParametrizedConverges D J X x z u ⟨nodeData D J c₀ c₁ p q, h⟩) :
    ParametrizedConverges D J X x z u ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ := by
  obtain ⟨r, hr⟩ := (parametrizedConverges_iff_convergesAlong u _).1 hc
  exact (parametrizedConverges_iff_convergesAlong u _).2 ⟨_, convergesAlong_swap u h r hr⟩

/-! ### Re-rooting is compatible with the generated equivalence -/

/-- Every valid building with one edge is a two-component building `twoLinked`. -/
theorem exists_eq_twoLinked (b : ParametrizedBuilding D J) (hE : b.val.edges = 1) :
    ∃ (c₀ c₁ : BuildingComponent D J) (l : BuildingLink) (h : (twoLinked D J c₀ c₁ l).Valid D J),
      b = ⟨twoLinked D J c₀ c₁ l, h⟩ := by
  obtain ⟨⟨edges, comp, par, link⟩, hv⟩ := b
  change edges = 1 at hE
  subst hE
  have heq : (⟨1, comp, par, link⟩ : FullBuildingData D J) =
      twoLinked D J (comp 0) (comp 1) (link 0) := by
    have hcomp : comp = ![comp 0, comp 1] := by
      funext v
      fin_cases v <;> rfl
    have hpar : par = fun _ ↦ 0 := by
      funext e
      obtain rfl : e = 0 := Subsingleton.elim _ _
      have h0 : par 0 < Fin.succ (0 : Fin 1) := hv.1 0
      apply Fin.ext
      have h1 : (par 0 : ℕ) < 1 := h0
      change (par 0 : ℕ) = 0
      omega
    have hlink : link = fun _ ↦ link 0 := by
      funext e
      rw [Subsingleton.elim e 0]
    unfold twoLinked
    rw [hpar]
    conv_lhs => rw [hcomp, hlink]
  exact ⟨comp 0, comp 1, link 0, heq ▸ hv, Subtype.ext heq⟩

/-- A generating reparametrization with a node building as source has a node building as target. -/
theorem exists_nodeData_of_reparametrizes {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    {h : (nodeData D J c₀ c₁ p q).Valid D J} {c : ParametrizedBuilding D J}
    (hr : BuildingReparametrizes D J ⟨nodeData D J c₀ c₁ p q, h⟩ c) :
    ∃ (c₀' c₁' : BuildingComponent D J) (p' q' : OnePoint ℂ)
      (h' : (nodeData D J c₀' c₁' p' q').Valid D J), c = ⟨nodeData D J c₀' c₁' p' q', h'⟩ := by
  have hE : c.val.edges = 1 := by
    have := (buildingSetoid_accounting D J (Relation.EqvGen.rel _ _ hr)).2.2
    exact this.symm
  obtain ⟨d₀, d₁, l, hl, rfl⟩ := exists_eq_twoLinked c hE
  obtain ⟨e, r, -, -, -, -, -, -, -, hlink, -, -⟩ := hr
  obtain ⟨j, -, -, hm⟩ := hlink (0 : Fin 1)
  cases l with
  | node p' q' => exact ⟨d₀, d₁, p', q', hl, rfl⟩
  | breaking k k' => exact (hm : False).elim

/-- A generating reparametrization with a node building as target has a node building as source. -/
theorem exists_nodeData_of_reparametrizes' {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    {h : (nodeData D J c₀ c₁ p q).Valid D J} {b : ParametrizedBuilding D J}
    (hr : BuildingReparametrizes D J b ⟨nodeData D J c₀ c₁ p q, h⟩) :
    ∃ (c₀' c₁' : BuildingComponent D J) (p' q' : OnePoint ℂ)
      (h' : (nodeData D J c₀' c₁' p' q').Valid D J), b = ⟨nodeData D J c₀' c₁' p' q', h'⟩ := by
  have hE : b.val.edges = 1 :=
    (buildingSetoid_accounting D J (Relation.EqvGen.rel _ _ hr)).2.2
  obtain ⟨d₀, d₁, l, hl, rfl⟩ := exists_eq_twoLinked b hE
  obtain ⟨e, r, -, -, -, -, -, -, -, hlink, -, -⟩ := hr
  obtain ⟨j, -, -, hm⟩ := hlink (0 : Fin 1)
  cases l with
  | node p' q' => exact ⟨d₀, d₁, p', q', hl, rfl⟩
  | breaking k k' => exact (hm : False).elim

/-- A bijection of `Fin 2` fixing `0` is the identity. -/
theorem fin_two_equiv_eq_self (e : Fin 2 ≃ Fin 2) (h0 : e 0 = 0) (v : Fin 2) : e v = v := by
  have h1 : e 1 = 1 := by
    have hne : e 1 ≠ e 0 := e.injective.ne (by decide)
    rw [h0] at hne
    revert hne
    generalize e 1 = t
    fin_cases t <;> simp
  fin_cases v
  · exact h0
  · exact h1

/-- **One generating step between node buildings gives one generating step between their
re-rootings** (the same reparametrizations, at the exchanged vertices). -/
theorem reparametrizes_swap {c₀ c₁ c₀' c₁' : BuildingComponent D J} {p q p' q' : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (h' : (nodeData D J c₀' c₁' p' q').Valid D J)
    (hr : BuildingReparametrizes D J ⟨nodeData D J c₀ c₁ p q, h⟩ ⟨nodeData D J c₀' c₁' p' q', h'⟩) :
    BuildingReparametrizes D J ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩
      ⟨nodeData D J c₁' c₀' q' p', nodeData_valid_swap h'⟩ := by
  obtain ⟨e, r, he0, hsrc, hmap, hside, hends, hend, hform, hlink, hen, hcl⟩ := hr
  have he : ∀ v : Fin ((⟨nodeData D J c₀ c₁ p q, h⟩ : ParametrizedBuilding D J).val.edges + 1),
      e v = v := fun v ↦ fin_two_equiv_eq_self e he0 v
  have hc := nodeData_component_swap c₀ c₁ p q
  have hc' := nodeData_component_swap c₀' c₁' p' q'
  refine ⟨Equiv.refl _, fun v ↦ r (Fin.rev v), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have := hsrc (Fin.rev v)
    rw [he] at this
    change (r (Fin.rev v)) '' ((nodeData D J c₁ c₀ q p).component v).source D J =
      ((nodeData D J c₁' c₀' q' p').component v).source D J
    rw [hc, hc']
    exact this
  · intro v w hw
    change w ∈ ((nodeData D J c₁ c₀ q p).component v).source D J at hw
    change ((nodeData D J c₁ c₀ q p).component v).map D J w =
      ((nodeData D J c₁' c₀' q' p').component v).map D J (r (Fin.rev v) w)
    rw [hc] at hw ⊢
    rw [hc']
    have := hmap (Fin.rev v) w hw
    rw [he] at this
    exact this
  · intro v a
    have := hside (Fin.rev v) a
    rw [he] at this
    change (r (Fin.rev v)) '' ((nodeData D J c₁ c₀ q p).component v).side D J a =
      ((nodeData D J c₁' c₀' q' p').component v).side D J a
    rw [hc, hc']
    exact this
  · intro v
    have := hends (Fin.rev v)
    rw [he] at this
    change ((nodeData D J c₁ c₀ q p).component v).ends D J =
      ((nodeData D J c₁' c₀' q' p').component v).ends D J
    rw [hc, hc']
    exact this
  · intro v i t ht
    change ((nodeData D J c₁ c₀ q p).component v).endPoint D J i = some t at ht
    rw [hc] at ht
    obtain ⟨s, hs, hst⟩ := hend (Fin.rev v) i t ht
    rw [he] at hs
    refine ⟨s, ?_, hst⟩
    change ((nodeData D J c₁' c₀' q' p').component v).endPoint D J i = some s
    rw [hc']
    exact hs
  · intro v w hw y t
    change (w : OnePoint ℂ) ∈ ((nodeData D J c₁ c₀ q p).component v).source D J at hw
    rw [hc] at hw
    have := hform (Fin.rev v) w hw y t
    rw [he] at this
    change ((nodeData D J c₁ c₀ q p).component v).oneForm D J w y t =
        ((nodeData D J c₁' c₀' q' p').component v).oneForm D J
          (((r (Fin.rev v)) (w : OnePoint ℂ)).elim 0 id)
          (fderiv ℝ (fun z : ℂ ↦ ((r (Fin.rev v)) (z : OnePoint ℂ)).elim 0 id) w y) t ∧
      ((nodeData D J c₁ c₀ q p).component v).structure D J (w : OnePoint ℂ) t =
        ((nodeData D J c₁' c₀' q' p').component v).structure D J (r (Fin.rev v) (w : OnePoint ℂ)) t
    rw [hc, hc']
    exact this
  · intro i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst hi
    refine ⟨(0 : Fin 1), rfl, rfl, ?_⟩
    obtain ⟨j, -, -, hm⟩ := hlink (0 : Fin 1)
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst hj
    change r 0 p = p' ∧ r 1 q = q' at hm
    exact ⟨hm.2, hm.1⟩
  · rw [energy_swap h, energy_swap h']
    exact hen
  · rw [class_swap h, class_swap h']
    exact hcl

/-- **Re-rooting is compatible with the generated equivalence.** If `b` and `c` are related by the
equivalence generated by `BuildingReparametrizes` and one of them is a node building, so is the other,
and their re-rootings are related too. -/
theorem eqvGen_swap {b c : ParametrizedBuilding D J}
    (hbc : Relation.EqvGen (BuildingReparametrizes D J) b c) :
    (∀ (c₀ c₁ : BuildingComponent D J) (p q : OnePoint ℂ) (h : (nodeData D J c₀ c₁ p q).Valid D J),
      b = ⟨nodeData D J c₀ c₁ p q, h⟩ →
        ∃ (c₀' c₁' : BuildingComponent D J) (p' q' : OnePoint ℂ)
          (h' : (nodeData D J c₀' c₁' p' q').Valid D J), c = ⟨nodeData D J c₀' c₁' p' q', h'⟩ ∧
          Relation.EqvGen (BuildingReparametrizes D J)
            ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩
            ⟨nodeData D J c₁' c₀' q' p', nodeData_valid_swap h'⟩) ∧
    (∀ (c₀' c₁' : BuildingComponent D J) (p' q' : OnePoint ℂ)
        (h' : (nodeData D J c₀' c₁' p' q').Valid D J),
      c = ⟨nodeData D J c₀' c₁' p' q', h'⟩ →
        ∃ (c₀ c₁ : BuildingComponent D J) (p q : OnePoint ℂ)
          (h : (nodeData D J c₀ c₁ p q).Valid D J), b = ⟨nodeData D J c₀ c₁ p q, h⟩ ∧
          Relation.EqvGen (BuildingReparametrizes D J)
            ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩
            ⟨nodeData D J c₁' c₀' q' p', nodeData_valid_swap h'⟩) := by
  induction hbc with
  | rel b c hr =>
      refine ⟨fun c₀ c₁ p q h hb ↦ ?_, fun c₀' c₁' p' q' h' hc ↦ ?_⟩
      · subst hb
        obtain ⟨c₀', c₁', p', q', h', rfl⟩ := exists_nodeData_of_reparametrizes hr
        exact ⟨c₀', c₁', p', q', h', rfl, Relation.EqvGen.rel _ _ (reparametrizes_swap h h' hr)⟩
      · subst hc
        obtain ⟨c₀, c₁, p, q, h, rfl⟩ := exists_nodeData_of_reparametrizes' hr
        exact ⟨c₀, c₁, p, q, h, rfl, Relation.EqvGen.rel _ _ (reparametrizes_swap h h' hr)⟩
  | refl b =>
      exact ⟨fun c₀ c₁ p q h hb ↦ ⟨c₀, c₁, p, q, h, hb, Relation.EqvGen.refl _⟩,
        fun c₀ c₁ p q h hb ↦ ⟨c₀, c₁, p, q, h, hb, Relation.EqvGen.refl _⟩⟩
  | symm b c _ ih =>
      refine ⟨fun c₀ c₁ p q h hc ↦ ?_, fun c₀' c₁' p' q' h' hb ↦ ?_⟩
      · obtain ⟨c₀', c₁', p', q', h', hb, hs⟩ := ih.2 c₀ c₁ p q h hc
        exact ⟨c₀', c₁', p', q', h', hb, Relation.EqvGen.symm _ _ hs⟩
      · obtain ⟨c₀, c₁, p, q, h, hc, hs⟩ := ih.1 c₀' c₁' p' q' h' hb
        exact ⟨c₀, c₁, p, q, h, hc, Relation.EqvGen.symm _ _ hs⟩
  | trans b c d _ _ ih₁ ih₂ =>
      refine ⟨fun c₀ c₁ p q h hb ↦ ?_, fun c₀'' c₁'' p'' q'' h'' hd ↦ ?_⟩
      · obtain ⟨c₀', c₁', p', q', h', hc, hs₁⟩ := ih₁.1 c₀ c₁ p q h hb
        obtain ⟨c₀'', c₁'', p'', q'', h'', hd, hs₂⟩ := ih₂.1 c₀' c₁' p' q' h' hc
        exact ⟨c₀'', c₁'', p'', q'', h'', hd, Relation.EqvGen.trans _ _ _ hs₁ hs₂⟩
      · obtain ⟨c₀', c₁', p', q', h', hc, hs₂⟩ := ih₂.2 c₀'' c₁'' p'' q'' h'' hd
        obtain ⟨c₀, c₁, p, q, h, hb, hs₁⟩ := ih₁.2 c₀' c₁' p' q' h' hc
        exact ⟨c₀, c₁, p, q, h, hb, Relation.EqvGen.trans _ _ _ hs₁ hs₂⟩

/-- **`FullConverges` transfers to the re-rooted building**: every sequence that `FullConverges` to
the class of a node building also `FullConverges` to the class of its re-rooting. -/
theorem fullConverges_swap (u : ℕ → D.Configurations X x z) {c₀ c₁ : BuildingComponent D J}
    {p q : OnePoint ℂ} (h : (nodeData D J c₀ c₁ p q).Valid D J)
    (hc : FullConverges D J X x z u (Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₀ c₁ p q, h⟩)) :
    FullConverges D J X x z u
      (Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩) := by
  obtain ⟨c₂, hc₂, hpc⟩ := hc
  have hr : Relation.EqvGen (BuildingReparametrizes D J) c₂ ⟨nodeData D J c₀ c₁ p q, h⟩ :=
    Quotient.exact hc₂
  obtain ⟨d₀, d₁, p', q', h', rfl, hs⟩ := (eqvGen_swap hr).2 c₀ c₁ p q h rfl
  exact ⟨_, Quotient.sound hs, parametrizedConverges_swap u h' hpc⟩

/-! ### (3) The chord ends of the root are an invariant of the building quotient -/

/-- The chord ends of the root component are invariant under the generated equivalence. -/
theorem rootEnds_eq_of_eqvGen {b c : ParametrizedBuilding D J}
    (h : Relation.EqvGen (BuildingReparametrizes D J) b c) :
    (b.val.component 0).ends D J = (c.val.component 0).ends D J := by
  induction h with
  | rel b c h =>
      obtain ⟨e, r, he0, -, -, -, hends, -⟩ := h
      have h0 := hends 0
      rw [he0] at h0
      exact h0
  | refl b => rfl
  | symm b c _ ih => exact ih.symm
  | trans b c d _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (D J) in
/-- The chord ends of the root component of a full building (well defined on the quotient). -/
def FullBuilding.rootEnds (b : FullBuilding D J) : List C(ChordInterval, M) :=
  Quotient.lift (s := buildingSetoid D J) (fun c ↦ (c.val.component 0).ends D J)
    (fun _ _ h ↦ rootEnds_eq_of_eqvGen h) b

theorem rootEnds_mk (c : ParametrizedBuilding D J) :
    FullBuilding.rootEnds D J (Quotient.mk (buildingSetoid D J) c) = (c.val.component 0).ends D J :=
  rfl

/-- **(3) A node building and its re-rooting are distinct points of `FullBuilding`** as soon as the
two components have different chord-end lists (for instance a main component and a disc). -/
theorem mk_ne_mk_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (hne : c₀.ends D J ≠ c₁.ends D J) :
    (Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₀ c₁ p q, h⟩ : FullBuilding D J) ≠
      Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ :=
  fun heq ↦ hne (congrArg (FullBuilding.rootEnds D J) heq)

/-- Main components have a nonempty list of chord ends. -/
theorem ends_main_ne_nil {m : ℕ} (Y : Fin (m + 1) → O)
    (y : ∀ i : Fin m, D.Generators (Y i.castSucc) (Y i.succ))
    (w : D.Generators (Y 0) (Y (Fin.last m))) (d : PolygonDomain m)
    (v : FilledPolygon (D.expand m Y d) (L ∘ Floer.FloerGeometry.sideLabels Y) (D.endPaths Y y w)) :
    (BuildingComponent.main m Y y w d v : BuildingComponent D J).ends D J ≠ [] := by
  simp [BuildingComponent.ends, List.ofFn_succ]

/-- Disc components have no chord ends. -/
theorem ends_disc (a : O) (δ : HolomorphicDisc I (L a) (J a)) :
    (BuildingComponent.disc a δ : BuildingComponent D J).ends D J = [] :=
  rfl

/-! ### The minimal-disc face buildings and their re-rooting -/

variable {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The face data of `DiscFaceBuildings` are the node building of the stationary strip (root) and the
disc (child) with flags `q` and `1`. -/
theorem faceData_eq_nodeData (hI : DiscFaceInputs D J μ) {a b : O} {input w : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input w) (d : PolygonDomain 1) (q : ℂ)
    (v : FaceRep f) :
    faceData hI f d q v = nodeData D J (stationaryRoot D J hI.markedStripData hI.closed w d)
      (.disc (faceFibre f).1 v.val.map) (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) :=
  rfl

/-- **The re-rooted face data**: root the disc, child the stationary strip, link `.node 1 q`. -/
def rerootedFaceData (hI : DiscFaceInputs D J μ) {a b : O} {input w : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input w) (d : PolygonDomain 1) (q : ℂ)
    (v : FaceRep f) : FullBuildingData D J :=
  nodeData D J (.disc (faceFibre f).1 v.val.map)
    (stationaryRoot D J hI.markedStripData hI.closed w d) ((1 : ℂ) : OnePoint ℂ) (q : OnePoint ℂ)

/-- The re-rooted face data are valid (for every `q` on the side of the face). -/
theorem rerootedFaceData_valid (hI : DiscFaceInputs D J μ) {a b : O} {input w : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input w) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f) :
    (rerootedFaceData hI f d q v).Valid D J :=
  nodeData_valid_swap (faceData_valid hI f d hq v)

/-- The re-rooted face data as a parametrized building. -/
def rerootedFaceParametrized (hI : DiscFaceInputs D J μ) {a b : O} {input w : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input w) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f) : ParametrizedBuilding D J :=
  ⟨rerootedFaceData hI f d q v, rerootedFaceData_valid hI f d hq v⟩

/-- **The re-rooted face building**: the class of the re-rooted reference face data. -/
def rerootedFaceBuilding (hI : DiscFaceInputs D J μ) {a b : O} {input w : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input w) : FullBuilding D J :=
  Quotient.mk (buildingSetoid D J)
    (rerootedFaceParametrized hI f canonicalDomain (referenceFlag_mem (faceUpper f)) (faceRepOut f))

/-- **Every sequence that `FullConverges` to a minimal-disc face building also `FullConverges` to the
re-rooted face building.** -/
theorem fullConverges_rerootedFaceBuilding (hI : DiscFaceInputs D J μ) {a b : O}
    {input w : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input w)
    (u : ℕ → D.Configurations X x z) (hu : FullConverges D J X x z u (faceBuildingAt hI f)) :
    FullConverges D J X x z u (rerootedFaceBuilding hI f) :=
  fullConverges_swap u (faceData_valid hI f canonicalDomain (referenceFlag_mem (faceUpper f))
    (faceRepOut f)) hu

/-- The root of the face building has the two chord ends of the stationary strip. -/
theorem rootEnds_faceBuildingAt (hI : DiscFaceInputs D J μ) {a b : O} {input w : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input w) :
    FullBuilding.rootEnds D J (faceBuildingAt hI f) ≠ [] := by
  change (stationaryRoot D J hI.markedStripData hI.closed w canonicalDomain).ends D J ≠ []
  exact ends_main_ne_nil _ _ _ _ _

/-- The root of the re-rooted face building is the disc, which has no chord ends. -/
theorem rootEnds_rerootedFaceBuilding (hI : DiscFaceInputs D J μ) {a b : O}
    {input w : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input w) :
    FullBuilding.rootEnds D J (rerootedFaceBuilding hI f) = [] :=
  rfl

/-- **The face building and its re-rooting are different points of `FullBuilding`.** -/
theorem rerootedFaceBuilding_ne (hI : DiscFaceInputs D J μ) {a b : O} {input w : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input w) :
    rerootedFaceBuilding hI f ≠ faceBuildingAt hI f := fun heq ↦
  rootEnds_faceBuildingAt hI f (by rw [← heq]; exact rootEnds_rerootedFaceBuilding hI f)

/-- **The re-rooted face building also realizes the face** (published `FaceRealization`, Boundary.lean):
the clause asks for some two distinct vertices carrying the stationary strip and the fibre disc, not for
the strip to be the root. So no published clause excludes a disc root. -/
theorem rerootedFaceBuilding_faceRealization (hI : DiscFaceInputs D J μ) (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (f : Floer.V2.StationaryBubbles D J μ 1 X x z) :
    FaceRealization D J μ X x z (Sum.inr f) (rerootedFaceBuilding hI (bubblesAt f)) := by
  unfold FaceRealization
  refine ⟨rerootedFaceParametrized hI (bubblesAt f) canonicalDomain (referenceFlag_mem _)
    (faceRepOut (bubblesAt f)), rfl, rfl, rfl, 1, 0, (show (1 : Fin 2) ≠ 0 by decide), ?_⟩
  unfold RepresentsStationaryBubble
  refine ⟨stationaryFill_energy D _ _ z _, rfl, ?_⟩
  rcases f with ⟨u | u, h⟩
  · unfold RepresentsDiscFibre
    let F := bubblesAt (D := D) (J := J) (μ := μ) (X := X) (x := x) (z := z) ⟨.inl u, h⟩
    exact ⟨(faceRepOut F).val, (faceRepOut F).property.1, rfl⟩
  · unfold RepresentsDiscFibre
    let F := bubblesAt (D := D) (J := J) (μ := μ) (X := X) (x := x) (z := z) ⟨.inr u, h⟩
    exact ⟨(faceRepOut F).val, (faceRepOut F).property.1, rfl⟩

/-! ### (4) Consequences for the published acceptance predicates -/

/-- **`BoundaryExhaustionAcceptance` fails** for every face assignment `represent` one of whose values
is (the class of) a node building `nodeData c₀ c₁ p q` and none of whose values has at its root the
chord ends of the child `c₁` (for instance: every value has a main-component root and `c₁` is a disc).
The existence clause of the predicate supplies a converging admissible sequence; its re-rooted limit has
one edge, so the exhaustion clause would have to represent it. -/
theorem not_boundaryExhaustionAcceptance {Face : Type} (admissible : Set (D.Configurations X x z))
    (represent : Face → FullBuilding D J) (f₀ : Face) {c₀ c₁ : BuildingComponent D J}
    {p q : OnePoint ℂ} (h : (nodeData D J c₀ c₁ p q).Valid D J)
    (hrep : represent f₀ = Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₀ c₁ p q, h⟩)
    (hroot : ∀ f, FullBuilding.rootEnds D J (represent f) ≠ c₁.ends D J) :
    ¬ BoundaryExhaustionAcceptance D J X x z admissible represent := by
  rintro ⟨-, hlim, hexh⟩
  obtain ⟨-, u, hu, hconv⟩ := hlim f₀
  rw [hrep] at hconv
  have hconv' := fullConverges_swap u h hconv
  have hedges : 0 < (Quotient.out (Quotient.mk (buildingSetoid D J)
      (⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩ : ParametrizedBuilding D J))).val.edges := by
    rw [fullBuilding_out_edges_mk]
    exact Nat.one_pos
  obtain ⟨f, hf⟩ := hexh u _ hu hconv' hedges
  exact hroot f (by rw [hf]; rfl)

/-- Consequently `CompactificationAcceptance` fails for every `toFull` one of whose face values, in
some positive arity and class, is a node building and none of whose face values there has the child's
chord ends at its root. -/
theorem not_compactificationAcceptance
    (toFull : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J)
    (hn : 0 < n) (B : NativeInterface.RelativeClass L)
    (f₀ : {e : NativeInterface.CodimensionOneFaces D J μ X x z //
      Floer.V2.stableEndClass D J μ X x z e = B})
    {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ} (h : (nodeData D J c₀ c₁ p q).Valid D J)
    (hrep : toFull n X x z B (Sum.inr f₀) =
      Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₀ c₁ p q, h⟩)
    (hroot : ∀ f, FullBuilding.rootEnds D J (toFull n X x z B (Sum.inr f)) ≠ c₁.ends D J) :
    ¬ CompactificationAcceptance D J μ toFull := fun hA ↦
  not_boundaryExhaustionAcceptance _ (fun f ↦ toFull n X x z B (Sum.inr f)) f₀ h hrep hroot
    (hA.2 n hn X x z B).2.1

/-- The same for the single-fibre contract `CompactificationFibreAcceptance`. -/
theorem not_compactificationFibreAcceptance
    (toFull : ∀ B : NativeInterface.RelativeClass L,
      Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J)
    (B : NativeInterface.RelativeClass L)
    (f₀ : {e : NativeInterface.CodimensionOneFaces D J μ X x z //
      Floer.V2.stableEndClass D J μ X x z e = B})
    {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ} (h : (nodeData D J c₀ c₁ p q).Valid D J)
    (hrep : toFull B (Sum.inr f₀) = Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₀ c₁ p q, h⟩)
    (hroot : ∀ f, FullBuilding.rootEnds D J (toFull B (Sum.inr f)) ≠ c₁.ends D J) :
    ¬ CompactificationFibreAcceptance D J μ X x z toFull := fun hA ↦
  not_boundaryExhaustionAcceptance _ (fun f ↦ toFull B (Sum.inr f)) f₀ h hrep hroot (hA.2 B).2.1

/-- The positive face buildings have a main-component root. -/
theorem rootEnds_positiveFaceBuilding (hU : UnaryComponentStable D J)
    (f : Floer.V2.PositiveBroken D X x z) :
    FullBuilding.rootEnds D J (positiveFaceBuilding D J X x z hU f) ≠ [] := by
  change (configComponent D J (orbitRep D f.2.2.2.val.val)).ends D J ≠ []
  exact ends_main_ne_nil _ _ _ _ _

/-- The minimal-disc face buildings of `DiscFaceBuildings` have a main-component root. -/
theorem rootEnds_discFaceBuilding (hI : DiscFaceInputs D J μ) {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))} (f : Floer.V2.StationaryBubbles D J μ 1 X x z) :
    FullBuilding.rootEnds D J (discFaceBuilding μ hI 1 X x z f) ≠ [] :=
  rootEnds_faceBuildingAt hI (bubblesAt f)

/-- **The exhaustion hypothesis `hexh` of `gate3Accepted_of_assembled` fails** for the published
stationary assignment `discFaceBuilding μ hI` as soon as one admissible sequence (arity one, class `B`)
`FullConverges` to one stationary face building. -/
theorem not_hexh [Nonempty (FullBuilding D J)] (hI : DiscFaceInputs D J μ)
    (hU : UnaryComponentStable D J) {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))} (B : NativeInterface.RelativeClass L)
    (f₀ : Floer.V2.StationaryBubbles D J μ 1 X x z) (u : ℕ → D.Configurations X x z)
    (hu : ∀ m, u m ∈ admissible D X x z B)
    (hconv : FullConverges D J X x z u (discFaceBuilding μ hI 1 X x z f₀)) :
    ¬ ∀ u b, (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
        0 < b.out.val.edges → ∃ f, faceMap D J μ hU (discFaceBuilding μ hI) 1 X x z f = b := by
  intro hexh
  have hconv' := fullConverges_rerootedFaceBuilding (X := X) (x := x) (z := z) hI (bubblesAt f₀) u hconv
  have hedges : 0 < (rerootedFaceBuilding hI (bubblesAt f₀)).out.val.edges := by
    unfold rerootedFaceBuilding
    rw [fullBuilding_out_edges_mk]
    exact Nat.one_pos
  obtain ⟨f, hf⟩ := hexh u _ hu hconv' hedges
  have hroot := rootEnds_rerootedFaceBuilding hI (bubblesAt f₀)
  rw [← hf] at hroot
  rcases f with g | g
  · exact rootEnds_positiveFaceBuilding hU g hroot
  · exact rootEnds_discFaceBuilding hI g hroot

/-- **Gate 3 and Gate 4 cannot both hold for the published assembly** `assembledFaceBuildings D J μ hU
(discFaceBuilding μ hI)` (positive faces `positiveFaceBuilding`, stationary faces the face buildings of
`DiscFaceBuildings`) as soon as one stationary-bubble face exists: Gate 4 makes its building a limit of
an admissible sequence, the re-rooted building is then a limit with one edge, and Gate 3's exhaustion
would represent it by a face building, all of which have a main-component root. -/
theorem not_gate3_and_gate4 [Nonempty (FullBuilding D J)] (hI : DiscFaceInputs D J μ)
    (hU : UnaryComponentStable D J) {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))} (f₀ : Floer.V2.StationaryBubbles D J μ 1 X x z) :
    ¬ ((assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).Gate3Accepted ∧
      (assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).Gate4Accepted) := by
  rintro ⟨h3, h4⟩
  obtain ⟨hlim, -⟩ := h4 1 Nat.one_pos X x z (Floer.V2.stableEndClass D J μ X x z (Sum.inr f₀))
  obtain ⟨u, hu, hconv⟩ := hlim ⟨Sum.inr f₀, rfl⟩
  obtain ⟨-, -, -, -, -, hexh⟩ :=
    h3 1 Nat.one_pos X x z (Floer.V2.stableEndClass D J μ X x z (Sum.inr f₀))
  exact not_hexh hI hU _ f₀ u hu hconv hexh

/-! ### Positive faces: the literal reversal is never valid -/

/-- A link `.breaking 0 j` is never valid: a breaking needs a positive end index on the parent. -/
theorem not_valid_of_breaking_zero (b : FullBuildingData D J) (e : Fin b.edges) (j : ℕ)
    (hl : b.link e = .breaking 0 j) : ¬ b.Valid D J := by
  intro hv
  have h2 := hv.2.1 e
  rw [hl] at h2
  obtain ⟨h0, -⟩ := h2
  exact lt_irrefl 0 h0

/-- The literal reversal of the positive face data of a broken pair: root the inner level, child the
outer level, the break `.breaking (start + 1) 0` read backwards as `.breaking 0 (start + 1)`. -/
def reversedPositiveFaceData (f : Floer.V2.PositiveBroken D X x z) : FullBuildingData D J :=
  twoLinked D J ((positiveFaceData D J X x z f).component 1)
    ((positiveFaceData D J X x z f).component 0) (.breaking 0 (f.1.start + 1))

/-- **The literal reversal of a positive face building is never valid.** -/
theorem reversedPositiveFaceData_not_valid (f : Floer.V2.PositiveBroken D X x z) :
    ¬ (reversedPositiveFaceData (D := D) (J := J) f).Valid D J :=
  not_valid_of_breaking_zero _ (0 : Fin 1) _ rfl

end Generic

/-! ### The retained geometries: every ordinary stage (the base stage included) and the local datum -/

section Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : _root_.JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStage.OrdinaryStageFamily G φ axes F aL) (s : Finset E)

open JainFirst.Unconditional.NativeRetainedUnaryGeometry in
/-- **For the retained stage geometry `P(s)`** (every stage, the base stage included): Gate 3 and
Gate 4 of the published assembly with the stage face buildings `stageDiscFaceBuilding` cannot both hold
once one stationary-bubble face exists. -/
theorem stage_not_gate3_and_gate4
    [Nonempty (FullBuilding (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)))]
    (X : Fin 2 → Option (Finset E))
    (x : ∀ i : Fin 1, (Stage.geometry G φ P s).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P s).Generators (X 0) (X (Fin.last 1)))
    (f₀ : Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 X x z) :
    ¬ ((assembledFaceBuildings (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s)
        (stageDiscFaceBuilding G φ P s)).Gate3Accepted ∧
      (assembledFaceBuildings (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s)
        (stageDiscFaceBuilding G φ P s)).Gate4Accepted) :=
  not_gate3_and_gate4 (stage_inputs G φ P s) (Stage.componentStable G φ P s) f₀

end Stage

section Trine

variable {ε : ℝ} (F : _root_.JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

open JainFirst.Unconditional.NativeRetainedUnaryGeometry in
/-- **For the retained local trine geometry `S = F.data aL`**: Gate 3 and Gate 4 of the published
assembly with the local face buildings `trineDiscFaceBuilding` cannot both hold once one
stationary-bubble face exists. -/
theorem trine_not_gate3_and_gate4
    [Nonempty (FullBuilding (Trine.geometry F aL) Trine.boundaryStructure)]
    (X : Fin 2 → Bool)
    (x : ∀ i : Fin 1, (Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
    (z : (Trine.geometry F aL).Generators (X 0) (X (Fin.last 1)))
    (f₀ : Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov 1 X x z) :
    ¬ ((assembledFaceBuildings (Trine.geometry F aL) Trine.boundaryStructure Trine.boundaryMaslov
        (Trine.componentStable F aL) (trineDiscFaceBuilding F aL)).Gate3Accepted ∧
      (assembledFaceBuildings (Trine.geometry F aL) Trine.boundaryStructure Trine.boundaryMaslov
        (Trine.componentStable F aL) (trineDiscFaceBuilding F aL)).Gate4Accepted) :=
  not_gate3_and_gate4 (trine_inputs F aL) (Trine.componentStable F aL) f₀

end Trine

end JainFirst.Unconditional.DiscLimits
