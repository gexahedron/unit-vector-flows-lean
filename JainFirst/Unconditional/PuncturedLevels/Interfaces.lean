module

public import JainFirst.Unconditional.EquationPassage.Interfaces
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
public import JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
public import JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

/-!
# Native map and smooth clauses at a principal level with excluded points: statements

New action (child of the equation-passage group; consumers `ordinary-low-dimensional-compactification`
and `strip-compactness--index-one-sequential-compactness`). The action `equation-convergence`
(`EquationPassage/`) gives, on a window `complexStrip \ Z` (`Z` finite), a `PrincipalLimit`: locally
uniform convergence of the translated strips and of all their chart jets on `complexStrip \ Z`. Its
consumer fit `principalLevel_clauses` converts this into the clauses of
`NativeInterface.V2.ParametrizedConverges` only for `Z = ∅`. Here `Z` is arbitrary (bubble points,
interior or on a boundary line), and the vertex may carry node flags.

* `StripJetConvergesOff Z F F₀` (A): convergence of the strip-coordinate maps and of all their chart
  derivatives taken within the closed strip, uniformly on compact subsets of `complexStrip \ Z`.
  `PrincipalJetBridge`: a `PrincipalLimit` gives it for maps equal on the window to the translated
  strips and to the limit.
* `PuncturedMapClause` (B, general): the all-chart map clause `AllChartMapConverges` of the original
  maps after the level gauges, on any locus `Λ` of the limit level that is relatively open in the
  source `coe '' d'.surface` and whose points have strip coordinate outside `Z`.
  `PuncturedVertexMapClause` (B, instance): `Λ = buildingLocus D J bb vtx` at a principal vertex
  `.main 1 X' x' z' d' w` of any building, under the single hypothesis that every point of that locus
  has strip coordinate outside `Z` (equivalently: every point of the surface whose strip coordinate
  lies in `Z` is a node flag of the vertex).
* `PuncturedVertexSmoothClause` (C): under the same hypothesis, the affine smooth clause
  `SmoothClauseAt` (literally the clause `Boundary.lean:344–359`) within `smoothBuildingLocus`.
* `PuncturedPrincipalLevelClauses` (D): for every member `P` of the class and every threshold `δ` of
  the action's own member statement `MemberPassage P δ`, the generalization of
  `principalLevel_clauses` to a principal vertex with node flags.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.PuncturedLevels

open JainFirst.Floer JainFirst.StripCompactness JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.EquationPassage JainFirst.NativeInterface.V2

set_option autoImplicit false

/-! ## A. Punctured strip jets -/

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth convergence in strip coordinates off the finite set `Z`: values, and all derivatives within
the closed strip in every target chart, uniformly on every compact subset of `complexStrip \ Z`. For
`Z = ∅` this is `Extraction.StripJetConverges`. -/
def StripJetConvergesOff (Z : Finset ℂ) (F : ℕ → ℂ → M) (F₀ : ℂ → M) : Prop :=
  (∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) →
      TendstoUniformlyOn F F₀ atTop K) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) → ∀ y : M,
      (∀ z ∈ K, F₀ z ∈ (extChartAt I y).source) → ∀ k : ℕ,
      TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ F m) complexStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I y ∘ F₀) complexStrip) atTop K

variable (I) in
/-- **A (bridge).** For any strip datum: a principal limit `v` of strips `w` on `complexStrip \ Z` gives
`StripJetConvergesOff Z F F₀` for any maps `F m`, `F₀` equal on the window to the strips and to `v`. -/
def PrincipalJetBridge : Prop :=
  ∀ (form : SmoothTwoForm I M) (A : StripData form) (L₀ L₁ : Set M)
    (x y : HamiltonianChord A L₀ L₁) (w : ℕ → Strip A x y) (Z : Finset ℂ) (v : ℂ → M)
    (F : ℕ → ℂ → M) (F₀ : ℂ → M),
    PrincipalLimit A L₀ L₁ w Z v →
    (∀ m, EqOn (F m) (w m).complexMap (complexStrip \ (Z : Set ℂ))) →
    EqOn F₀ v (complexStrip \ (Z : Set ℂ)) →
    StripJetConvergesOff (I := I) Z F F₀

/-! ## B. The map clause on a punctured locus -/

variable (I) in
/-- **B (general).** Punctured strip jets of a level give the all-chart map clause of
`ParametrizedConverges` for the level gauges on every locus `Λ` of the limit level that lies in its
source `coe '' d'.surface`, is relatively open there, and whose points have strip coordinate outside
`Z`. -/
def PuncturedMapClause : Prop :=
  ∀ (sol : ℕ → ℂ → M) (dseq : ℕ → PolygonDomain 1) (cs : ℕ → ℝ) (sol₀ : ℂ → M)
    (d' : PolygonDomain 1) (Z : Finset ℂ) (Λ : Set (OnePoint ℂ)),
    (∀ m, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (sol m) (dseq m).surface) →
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ sol₀ d'.surface →
    Λ ⊆ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface →
    (∀ p ∈ Λ, ∃ U ∈ 𝓝 p, (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface ∩ U ⊆ Λ) →
    (∀ z ∈ d'.surface, (z : OnePoint ℂ) ∈ Λ → stripCoordC d' z ∉ (Z : Set ℂ)) →
    StripJetConvergesOff (I := I) Z (fun m ↦ levelStripMap (sol m) (dseq m) (cs m))
      (levelStripMap sol₀ d' 0) →
    AllChartMapConverges (I := I) (fun m w ↦ w.elim (sol m 0) (sol m))
      (fun w ↦ w.elim (sol₀ 0) sol₀) (fun m ↦ levelGauge (dseq m) d' (cs m)) Λ

end General

/-! ## B and C at a principal vertex of a building -/

section Vertex

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The smooth clause of `ParametrizedConverges` (`NativeInterface/V2/Boundary.lean:344–359`) at one
vertex `vtx` of a building, for source maps `f m` and vertex gauges `r m`, copied literally
(`ParametrizedConverges` has it with `f m = (u m).val.2.solution.toFun` and `r = r vtx`). -/
def SmoothClauseAt (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) (bb : ParametrizedBuilding D J)
    (vtx : Fin (bb.val.edges + 1)) (f : ℕ → ℂ → M) (r : ℕ → SphereAutomorphism) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ smoothBuildingLocus D J bb vtx →
    (∀ e, ∀ p q, bb.val.link e = .node p q →
      (bb.val.parent e = vtx → p ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) ∧
      (e.succ = vtx → q ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K)) →
    ∀ y : M, (∀ w ∈ K, (bb.val.component vtx).map D J (w : OnePoint ℂ) ∈
      (extChartAt I y).source) → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun m ↦ iteratedFDerivWithin ℝ k
          (fun w : ℂ ↦ extChartAt I y (f m (((r m) (w : OnePoint ℂ)).elim 0 id)))
            (smoothBuildingLocus D J bb vtx))
        (iteratedFDerivWithin ℝ k
          (fun w : ℂ ↦ extChartAt I y ((bb.val.component vtx).map D J (w : OnePoint ℂ)))
            (smoothBuildingLocus D J bb vtx))
        atTop K

variable (I) in
/-- **B (vertex).** At a principal vertex `.main 1 X' x' z' d' w` of any building (any filled polygon
`w`, stationary strips included), if every point of `buildingLocus D J bb vtx` has strip coordinate
outside `Z`, punctured strip jets of the level maps of `u m` give the map clause of
`ParametrizedConverges` at `vtx` on `buildingLocus D J bb vtx` for the level gauges. -/
def PuncturedVertexMapClause : Prop :=
  ∀ {O : Type} {form : SmoothTwoForm I M} {L : O → Set M}
    (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
    (X : Fin 2 → O) (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (u : ℕ → D.Configurations X x z)
    (bb : ParametrizedBuilding D J) (vtx : Fin (bb.val.edges + 1)) (X' : Fin 2 → O)
    (x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ))
    (z' : D.Generators (X' 0) (X' (Fin.last 1))) (d' : PolygonDomain 1)
    (w : FilledPolygon (D.expand 1 X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')),
    bb.val.component vtx = .main 1 X' x' z' d' w →
    ∀ (c : ℕ → ℝ) (Z : Finset ℂ),
    (∀ q ∈ d'.surface, (q : OnePoint ℂ) ∈ buildingLocus D J bb vtx →
      stripCoordC d' q ∉ (Z : Set ℂ)) →
    StripJetConvergesOff (I := I) Z
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
      (levelStripMap w.solution.toFun d' 0) →
    AllChartMapConverges (I := I)
      (fun m q ↦ q.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((bb.val.component vtx).map D J) (fun m ↦ levelGauge (u m).val.1 d' (c m))
      (buildingLocus D J bb vtx)

variable (I) in
/-- **C (vertex).** Under the same hypotheses as `PuncturedVertexMapClause`, the affine smooth clause
of `ParametrizedConverges` at `vtx` within `smoothBuildingLocus D J bb vtx` for the level gauges. -/
def PuncturedVertexSmoothClause : Prop :=
  ∀ {O : Type} {form : SmoothTwoForm I M} {L : O → Set M}
    (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
    (X : Fin 2 → O) (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (u : ℕ → D.Configurations X x z)
    (bb : ParametrizedBuilding D J) (vtx : Fin (bb.val.edges + 1)) (X' : Fin 2 → O)
    (x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ))
    (z' : D.Generators (X' 0) (X' (Fin.last 1))) (d' : PolygonDomain 1)
    (w : FilledPolygon (D.expand 1 X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')),
    bb.val.component vtx = .main 1 X' x' z' d' w →
    ∀ (c : ℕ → ℝ) (Z : Finset ℂ),
    (∀ q ∈ d'.surface, (q : OnePoint ℂ) ∈ buildingLocus D J bb vtx →
      stripCoordC d' q ∉ (Z : Set ℂ)) →
    StripJetConvergesOff (I := I) Z
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
      (levelStripMap w.solution.toFun d' 0) →
    SmoothClauseAt D J bb vtx (fun m ↦ (u m).val.2.solution.toFun)
      (fun m ↦ levelGauge (u m).val.1 d' (c m))

end Vertex

/-! ## D. Every member of the class of ordinary-stage families -/

section Members

open JainFirst.Pairwise JainFirst.Floer.V4 JainFirst.Unconditional.OrdinaryStage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- The member statement of the action `equation-convergence` at the threshold `δ`: the body of
`PrincipalEquationPassage` (`EquationPassage/Interfaces.lean:116`) for the member `P`, so that
`PrincipalEquationPassage G φ a F aL ↔ ∀ P, ∃ δ > 0, MemberPassage G φ a F aL P δ` holds by `Iff.rfl`. -/
def MemberPassage (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) : Prop :=
  ∀ (s : Finset E) (x y : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
    (u : ℕ → Strip (P.data s) x y) (c : ℕ → ℝ) (Z : Finset ℂ),
    WindowEnergySmall δ (fun m ↦ (u m).longitudinalShift (c m)) Z →
      (∀ v : ℂ → Dart E → UnitSphere,
          TendstoLocallyUniformlyOn (fun m ↦ ((u m).longitudinalShift (c m)).complexMap) v atTop
            (complexStrip \ (Z : Set ℂ)) →
        PrincipalLimit (P.data s) G.vertexConstraint (edgeStage s)
          (fun m ↦ (u m).longitudinalShift (c m)) Z v) ∧
      ∃ (σ : ℕ → ℕ) (v : ℂ → Dart E → UnitSphere), StrictMono σ ∧
        PrincipalLimit (P.data s) G.vertexConstraint (edgeStage s)
          (fun m ↦ (u (σ m)).longitudinalShift (c (σ m))) Z v

/-- **D (fit for members).** For every member `P` of the class and every threshold `δ` of its member
statement of `equation-convergence` (e.g. the `δ` of `principalEquationPassage G φ a F aL P`): for every
stage `s`, native geometry with the actual unary marked data, pair datum `P.data s` and the two stage
branes, sequence of unary configurations `u m`, building `bb` with a principal vertex
`.main 1 ![l₀, l₁] x' z' d' w`, centres `c` and finite set `Z`: if the converted translated strips have
no concentration at level `δ` off `Z`, the level maps converge locally uniformly on `complexStrip \ Z`
to the level map of `w`, and every point of `buildingLocus D J bb vtx` has strip coordinate outside `Z`,
then the punctured strip jets converge, and the map clause (on `buildingLocus`), the smooth clause
(within `smoothBuildingLocus`) and the equation clause of `ParametrizedConverges` hold at that vertex
for the level gauges. -/
def PuncturedPrincipalLevelClauses : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ), MemberPassage G φ a F aL P δ →
  ∀ (s : Finset E) {O : Type} {L : O → Set (Dart E → UnitSphere)}
    (D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L)
    (J : O → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    {l₀ l₁ : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩),
    D.pairData l₀ l₁ = P.data s → L l₀ = G.vertexConstraint → L l₁ = edgeStage s →
    ∀ {input output : D.Generators l₀ l₁}
    (u : ℕ → D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ input) output)
    (bb : ParametrizedBuilding D J) (vtx : Fin (bb.val.edges + 1))
    (x' : ∀ i : Fin 1, D.Generators ((![l₀, l₁] : Fin 2 → O) i.castSucc)
      ((![l₀, l₁] : Fin 2 → O) i.succ))
    (z' : D.Generators ((![l₀, l₁] : Fin 2 → O) 0) ((![l₀, l₁] : Fin 2 → O) (Fin.last 1)))
    (d' : PolygonDomain 1)
    (w : FilledPolygon (D.expand 1 ![l₀, l₁] d') (L ∘ FloerGeometry.sideLabels ![l₀, l₁])
      (D.endPaths ![l₀, l₁] x' z')),
    bb.val.component vtx = .main 1 ![l₀, l₁] x' z' d' w →
    ∀ (c : ℕ → ℝ) (Z : Finset ℂ),
    WindowEnergySmall δ (fun m ↦
      (unaryConfigurationStrip D l₀ l₁ input output hData (u m)).val.longitudinalShift (c m)) Z →
    TendstoLocallyUniformlyOn
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
      (levelStripMap w.solution.toFun d' 0) atTop (complexStrip \ (Z : Set ℂ)) →
    (∀ q ∈ d'.surface, (q : OnePoint ℂ) ∈ buildingLocus D J bb vtx →
      stripCoordC d' q ∉ (Z : Set ℂ)) →
    StripJetConvergesOff (I := sphereProductModel (Dart E)) Z
        (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
        (levelStripMap w.solution.toFun d' 0) ∧
      AllChartMapConverges (I := sphereProductModel (Dart E))
        (fun m q ↦ q.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
        ((bb.val.component vtx).map D J) (fun m ↦ levelGauge (u m).val.1 d' (c m))
        (buildingLocus D J bb vtx) ∧
      SmoothClauseAt D J bb vtx (fun m ↦ (u m).val.2.solution.toFun)
        (fun m ↦ levelGauge (u m).val.1 d' (c m)) ∧
      EquationConverges (I := sphereProductModel (Dart E))
        (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1))
        (fun m q ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure q).toEndomorphism)
        ((bb.val.component vtx).oneForm D J)
        (fun q ↦ (bb.val.component vtx).structure D J (q : OnePoint ℂ))
        (fun m ↦ levelGauge (u m).val.1 d' (c m))
        (smoothBuildingLocus D J bb vtx)

end Members

end JainFirst.Unconditional.PuncturedLevels
