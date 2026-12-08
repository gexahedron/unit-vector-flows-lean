module

public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Unconditional.Extraction.PositiveFaceBuildings

/-!
# Native limits are rooted at the output end (regression for the re-rooting repair)

This module is NOT a blueprint action. It replaces the finding module `Rerooting.lean` (commit
96e8bdc8, record `blueprint/evidence/rerooting-finding-referee.md`), which proved that the published
convergence `NativeInterface.V2.ParametrizedConverges` let one sequence converge both to a two-component
node building and to its re-rooting, two different points of `FullBuilding`. The repair adds ONE
conjunct to the external clause of `ParametrizedConverges` (`JainFirst/NativeInterface/V2/Boundary.lean`):
`external 0 = (0, 0)`, the output end `0` of the sequence is end `0` of the root. This module proves the
positive statements under the repaired definition.

* The root of a limit carries the output end: `root_ends_zero_of_parametrizedConverges`
  (`((b.val.component 0).ends D J)[0]? = some (D.endPaths X x z 0)`), `rootEnds_zero_of_fullConverges`
  (on the quotient, `FullBuilding.rootEnds`) and `rootEnds_zero_eq_output_of_fullConverges` (the output
  chord `z.val`); hence the root of a limit is neither a disc nor a sphere component
  (`root_ends_ne_nil_of_parametrizedConverges`, `root_ne_disc_of_parametrizedConverges`,
  `root_ne_sphere_of_parametrizedConverges`, `rootEnds_ne_nil_of_fullConverges`).
* Re-rooting no longer produces limits: `not_fullConverges_swap` (no sequence converges to the re-rooting
  of a valid node building whose child has no chord ends), `fullConverges_not_swap`; for the minimal-disc
  face buildings of `DiscFaceBuildings`: `not_fullConverges_rerootedFaceBuilding`,
  `fullConverges_faceBuildingAt_not_rerooted`.

Facts about the carrier that do not concern convergence are kept (they remain true): the re-rooted
data of a valid node building are valid (`nodeData_valid_swap`); the chord ends of the root are an
invariant of `buildingSetoid` (`rootEnds_eq_of_eqvGen`, `FullBuilding.rootEnds`), so a node building and its
re-rooting are different points of `FullBuilding` when the two components have different end lists
(`mk_ne_mk_swap`, `rerootedFaceBuilding_ne`); the published `FaceRealization` clause does not fix the root
(`rerootedFaceBuilding_faceRealization`), the convergence clause now does; the literal reversal of a
positive face building is never valid (`reversedPositiveFaceData_not_valid`). The two-component data
`twoLinked`, `nodeData` and `exists_eq_twoLinked` are used by `Identification` and by
`DesignatedDiscLimitClassification`.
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

/-- **Validity of the re-rooted data.** Every clause of `FullBuildingData.Valid` is symmetric for a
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

variable {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-! ### Two-component buildings -/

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

/-! ### The chord ends of the root are an invariant of the building quotient -/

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

/-- **A node building and its re-rooting are distinct points of `FullBuilding`** as soon as the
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

/-! ### The root of a native limit carries the output end -/

/-- **The root of a native limit carries the output end at end `0`**: the external clause of
`ParametrizedConverges` sends the output end `0` of the sequence to end `0` of the root
(`external 0 = (0, 0)`), and end `0` of the sequence is the output chord path. -/
theorem root_ends_zero_of_parametrizedConverges {u : ℕ → D.Configurations X x z}
    {b : ParametrizedBuilding D J} (h : ParametrizedConverges D J X x z u b) :
    ((b.val.component 0).ends D J)[0]? = some (D.endPaths X x z 0) := by
  obtain ⟨_, -, -, -, -, -, -, ⟨ext, -, hends, -, -, hroot⟩, -⟩ := h
  have h0 := hends 0
  rw [hroot] at h0
  exact h0

/-- **The root of a native limit has chord ends**: it is a main component, not a disc or a sphere. -/
theorem root_ends_ne_nil_of_parametrizedConverges {u : ℕ → D.Configurations X x z}
    {b : ParametrizedBuilding D J} (h : ParametrizedConverges D J X x z u b) :
    (b.val.component 0).ends D J ≠ [] := by
  intro hnil
  have h0 := root_ends_zero_of_parametrizedConverges h
  rw [hnil] at h0
  simp at h0

/-- The root of a native limit is not a disc component. -/
theorem root_ne_disc_of_parametrizedConverges {u : ℕ → D.Configurations X x z}
    {b : ParametrizedBuilding D J} (h : ParametrizedConverges D J X x z u b) (a : O)
    (δ : HolomorphicDisc I (L a) (J a)) : b.val.component 0 ≠ .disc a δ := fun hd ↦
  root_ends_ne_nil_of_parametrizedConverges h
    ((congrArg (fun c : BuildingComponent D J ↦ c.ends D J) hd).trans (ends_disc a δ))

/-- The root of a native limit is not a sphere component. -/
theorem root_ne_sphere_of_parametrizedConverges {u : ℕ → D.Configurations X x z}
    {b : ParametrizedBuilding D J} (h : ParametrizedConverges D J X x z u b) (a : O)
    (S : SmoothAlmostComplexStructure I M) (σ : HolomorphicSphere S) :
    b.val.component 0 ≠ .sphere a S σ := fun hs ↦
  root_ends_ne_nil_of_parametrizedConverges h
    ((congrArg (fun c : BuildingComponent D J ↦ c.ends D J) hs).trans rfl)

/-- **On the quotient: the root of a `FullConverges` limit carries the output end at end `0`.** -/
theorem rootEnds_zero_of_fullConverges {u : ℕ → D.Configurations X x z} {B : FullBuilding D J}
    (h : FullConverges D J X x z u B) :
    (FullBuilding.rootEnds D J B)[0]? = some (D.endPaths X x z 0) := by
  obtain ⟨c, rfl, hc⟩ := h
  rw [rootEnds_mk]
  exact root_ends_zero_of_parametrizedConverges hc

/-- The same with the output chord of the sequence: end `0` of the root of a `FullConverges` limit is
`z`. This is the hypothesis `hRoot` of the outgoing-root readings of
`DesignatedDiscLimitClassification`. -/
theorem rootEnds_zero_eq_output_of_fullConverges {u : ℕ → D.Configurations X x z}
    {B : FullBuilding D J} (h : FullConverges D J X x z u B) :
    (FullBuilding.rootEnds D J B)[0]? = some z.val := by
  have hOut : D.endPaths X x z 0 = z.val := rfl
  rw [← hOut]
  exact rootEnds_zero_of_fullConverges h

/-- The root of a `FullConverges` limit has chord ends. -/
theorem rootEnds_ne_nil_of_fullConverges {u : ℕ → D.Configurations X x z} {B : FullBuilding D J}
    (h : FullConverges D J X x z u B) : FullBuilding.rootEnds D J B ≠ [] := by
  intro hnil
  have h0 := rootEnds_zero_of_fullConverges h
  rw [hnil] at h0
  simp at h0

/-- **Regression for the re-rooting finding, generic form.** If the child `c₁` of a valid node building
has no chord ends (a disc or a sphere), no sequence converges to the re-rooted building
`nodeData c₁ c₀ q p`. (The finding module proved the opposite, `fullConverges_swap`, for the
unrepaired definition.) -/
theorem not_fullConverges_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (hc₁ : c₁.ends D J = [])
    (u : ℕ → D.Configurations X x z) :
    ¬ FullConverges D J X x z u
      (Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩) :=
  fun hu ↦ rootEnds_ne_nil_of_fullConverges hu hc₁

/-- A sequence converging to a valid node building whose child has no chord ends does not converge to
the re-rooted building. -/
theorem fullConverges_not_swap {c₀ c₁ : BuildingComponent D J} {p q : OnePoint ℂ}
    (h : (nodeData D J c₀ c₁ p q).Valid D J) (hc₁ : c₁.ends D J = [])
    (u : ℕ → D.Configurations X x z) :
    FullConverges D J X x z u (Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₀ c₁ p q, h⟩) →
      ¬ FullConverges D J X x z u
        (Quotient.mk (buildingSetoid D J) ⟨nodeData D J c₁ c₀ q p, nodeData_valid_swap h⟩) :=
  fun _ ↦ not_fullConverges_swap h hc₁ u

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

/-- **Regression for the re-rooting finding: the re-rooted face building is not a limit.** The root of
`rerootedFaceBuilding` is the disc, which has no chord ends, so no sequence converges to it. -/
theorem not_fullConverges_rerootedFaceBuilding (hI : DiscFaceInputs D J μ) {a b : O}
    {input w : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input w)
    (u : ℕ → D.Configurations X x z) :
    ¬ FullConverges D J X x z u (rerootedFaceBuilding hI f) := fun h ↦
  rootEnds_ne_nil_of_fullConverges h (rootEnds_rerootedFaceBuilding hI f)

/-- **A sequence converging to a minimal-disc face building does not converge to its re-rooting**
(the finding module proved the opposite, `fullConverges_rerootedFaceBuilding`, for the unrepaired
definition). -/
theorem fullConverges_faceBuildingAt_not_rerooted (hI : DiscFaceInputs D J μ) {a b : O}
    {input w : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input w)
    (u : ℕ → D.Configurations X x z) :
    FullConverges D J X x z u (faceBuildingAt hI f) →
      ¬ FullConverges D J X x z u (rerootedFaceBuilding hI f) :=
  fun _ ↦ not_fullConverges_rerootedFaceBuilding hI f u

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

end JainFirst.Unconditional.DiscLimits
