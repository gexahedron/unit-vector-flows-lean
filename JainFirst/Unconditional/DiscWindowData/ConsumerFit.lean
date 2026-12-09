module

public import JainFirst.Unconditional.DiscWindowData.BoundaryWindows
public import JainFirst.Unconditional.Extraction.StripChainConvergence

/-!
# Consumer fit: the equation clause of `ParametrizedConverges` at a disc vertex (statement D)

At a vertex `v` of a building whose component is a holomorphic disc `.disc l w`, the clause
`EquationConverges` of `NativeInterface.V2.ParametrizedConverges` (`Boundary.lean`) has target
one-form `0` (`BuildingComponent.oneForm`) and target structure `J l`
(`BuildingComponent.structure`), on the locus `smoothBuildingLocus`, which for a disc is the closed
disc minus the finitely many node flags of `v` (`smoothBuildingLocus_disc`, `nodeFlags_finite`),
a set with unique derivatives (`uniqueDiffOn_smoothBuildingLocus_disc`).

* `discVertex_equationConverges`: for every member `P`, stage `s`, every native geometry whose
  unary data on the pair `(l₀, l₁)` are those of `P.data s` (`UnaryStripData D l₀ l₁`,
  `D.pairData l₀ l₁ = P.data s`, as in the principal-vertex fit of
  `equation-convergence--physical-data`), every disc vertex whose label structure is
  `J l = potentialProductStructure (Dart E)` (true for the graph application
  `J := fun _ ↦ potentialProductStructure (Dart E)`), and every vertex gauge whose pulled-back
  time collapses to `t₀ ∈ {0, 1}` on the smooth locus: the literal clause.
* `discVertex_equationConverges_boundaryWindow`: the same, unconditionally in the gauges, along
  the boundary windows `boundaryWindowGauge (u m).domain (σ m) (2t₀ - 1) (ε m)`, for a disc
  vertex with a node flag at `1` (`1 ∈ nodeFlags bb v`).

Which boundary time belongs to which label: the side `0` of a unary domain carries the label
`sideLabels X 0 = X 1` and the strip time `1`, the side `1` the label `X 0` and the time `0`
(`FloerGeometry.sideLabels`, `UnaryStrip.unaryTime_onSide_zero`, `unaryTime_onSide_one`). So a disc
on `L (X 0)` (the `.inl` branch of `RepresentsStationaryBubble`) sits at `t₀ = 0` and a disc on
`L (X 1)` (the `.inr` branch) at `t₀ = 1`; both values are covered.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology Metric
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscWindowData

open JainFirst.Floer JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Locus

variable {Em Hm M O : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}

/-- The finite node flags of the vertex `v`. -/
def nodeFlags (b : ParametrizedBuilding D J) (v : Fin (b.val.edges + 1)) : Set ℂ :=
  {z | ∃ e p q, b.val.link e = .node p q ∧
    ((b.val.parent e = v ∧ (z : OnePoint ℂ) = p) ∨ (e.succ = v ∧ (z : OnePoint ℂ) = q))}

theorem nodeFlags_finite (b : ParametrizedBuilding D J) (v : Fin (b.val.edges + 1)) :
    (nodeFlags b v).Finite := by
  have hsub : nodeFlags b v ⊆ ⋃ e : Fin b.val.edges, {z : ℂ | ∃ p q,
      b.val.link e = .node p q ∧ ((z : OnePoint ℂ) = p ∨ (z : OnePoint ℂ) = q)} := by
    rintro z ⟨e, p, q, he, h⟩
    exact mem_iUnion.2 ⟨e, p, q, he, h.imp And.right And.right⟩
  have hs : ∀ c : OnePoint ℂ, {z : ℂ | (z : OnePoint ℂ) = c}.Finite := fun c ↦
    Subsingleton.finite fun _ hx _ hy ↦ OnePoint.coe_injective (hx.trans hy.symm)
  refine (finite_iUnion fun e ↦ ?_).subset hsub
  cases hl : b.val.link e with
  | node p₀ q₀ =>
    refine ((hs p₀).union (hs q₀)).subset ?_
    rintro z ⟨p, q, he, hz⟩
    obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj he
    exact hz
  | breaking i j =>
    refine finite_empty.subset ?_
    rintro z ⟨p, q, he, -⟩
    exact BuildingLink.noConfusion he

/-- The smooth locus of a disc vertex is the closed disc minus its node flags. -/
theorem smoothBuildingLocus_disc {b : ParametrizedBuilding D J} {v : Fin (b.val.edges + 1)}
    {l : O} {w : Floer.HolomorphicDisc I (L l) (J l)} (hv : b.val.component v = .disc l w) :
    smoothBuildingLocus D J b v = closedDisc ∩ (nodeFlags b v)ᶜ := by
  ext z
  simp only [smoothBuildingLocus, mem_ofPred_eq, hv, BuildingComponent.source, mem_inter_iff,
    mem_compl_iff, nodeFlags]
  constructor
  · rintro ⟨⟨z', hz', hzz⟩, hn⟩
    refine ⟨OnePoint.coe_injective hzz ▸ hz', ?_⟩
    rintro ⟨e, p, q, he, (⟨hpe, hzp⟩ | ⟨hqe, hzq⟩)⟩
    · exact (hn e p q he).1 hpe hzp
    · exact (hn e p q he).2 hqe hzq
  · rintro ⟨hz, hn⟩
    exact ⟨⟨z, hz, rfl⟩, fun e p q he ↦ ⟨fun hpe hzp ↦ hn ⟨e, p, q, he, Or.inl ⟨hpe, hzp⟩⟩,
      fun hqe hzq ↦ hn ⟨e, p, q, he, Or.inr ⟨hqe, hzq⟩⟩⟩⟩

/-- The smooth locus of a disc vertex has unique derivatives. -/
theorem uniqueDiffOn_smoothBuildingLocus_disc {b : ParametrizedBuilding D J}
    {v : Fin (b.val.edges + 1)} {l : O} {w : Floer.HolomorphicDisc I (L l) (J l)}
    (hv : b.val.component v = .disc l w) : UniqueDiffOn ℝ (smoothBuildingLocus D J b v) := by
  rw [smoothBuildingLocus_disc hv]
  exact (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩).inter
    (nodeFlags_finite b v).isClosed.isOpen_compl

/-- With a node flag at `1`, the smooth locus of a disc vertex lies in `closedDisc \ {1}`. -/
theorem smoothBuildingLocus_disc_subset {b : ParametrizedBuilding D J}
    {v : Fin (b.val.edges + 1)} {l : O} {w : Floer.HolomorphicDisc I (L l) (J l)}
    (hv : b.val.component v = .disc l w) (hflag : (1 : ℂ) ∈ nodeFlags b v) :
    smoothBuildingLocus D J b v ⊆ closedDisc \ {1} := by
  rw [smoothBuildingLocus_disc hv]
  rintro z ⟨hz, hzF⟩
  exact ⟨hz, fun h1 ↦ hzF (by rw [mem_singleton_iff.1 h1]; exact hflag)⟩

end Locus

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "ωₛ" => sphereProductForm (Dart E)

/-- **Fit (D1).** The clause `EquationConverges` of `ParametrizedConverges` at a disc vertex
labelled `l` with `J l = J₀`, for a native geometry whose unary data on `(l₀, l₁)` are those of
the same stage datum `P.data s`, along any vertex gauges collapsing the time to `t₀ ∈ {0, 1}` on the
smooth locus. -/
theorem discVertex_equationConverges (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    {O : Type} {L : O → Set Mₛ} (D : NativeInterface.Geometry (form := ωₛ) L)
    (J : O → SmoothAlmostComplexStructure Iₛ Mₛ) {l₀ l₁ : O} (hP : UnaryStripData D l₀ l₁)
    (hpair : D.pairData l₀ l₁ = P.data s)
    {x : ∀ i : Fin 1,
      D.Generators ((![l₀, l₁] : Fin 2 → O) i.castSucc) ((![l₀, l₁] : Fin 2 → O) i.succ)}
    {z : D.Generators ((![l₀, l₁] : Fin 2 → O) 0) ((![l₀, l₁] : Fin 2 → O) (Fin.last 1))}
    (u : ℕ → D.Configurations ![l₀, l₁] x z) (bb : ParametrizedBuilding D J)
    (v : Fin (bb.val.edges + 1)) {l : O} (hJ : J l = V4.potentialProductStructure (Dart E))
    (hv : ∃ w : Floer.HolomorphicDisc Iₛ (L l) (J l), bb.val.component v = .disc l w)
    (r : ℕ → SphereAutomorphism) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hcol : TimeCollapses (fun m ↦ (u m).val.1) r (smoothBuildingLocus D J bb v) t₀) :
    EquationConverges (I := Iₛ)
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1))
      (fun m w ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure w).toEndomorphism)
      ((bb.val.component v).oneForm D J)
      (fun w ↦ (bb.val.component v).structure D J (w : OnePoint ℂ))
      r (smoothBuildingLocus D J bb v) := by
  obtain ⟨ud, hv⟩ := hv
  have hdata : ∀ d : PolygonDomain 1,
      D.polygonData 1 ![l₀, l₁] d = UnaryStrip.polygonData (P.data s) d := fun d ↦ by
    rw [hP d, hpair]
  have hsrc : (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1)) =
      fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData (P.data s) (u m).val.1) := by
    funext m
    rw [hdata]
  have hsrcJ : (fun m (w : ℂ) (y : Mₛ) ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure
      w).toEndomorphism y) = fun m w y ↦
        ((UnaryStrip.polygonData (P.data s) (u m).val.1).complexStructure w).toEndomorphism y := by
    funext m w
    rw [hdata]
  have htgt : (bb.val.component v).oneForm D J = fun _ _ _ ↦ 0 := by
    rw [hv]
    rfl
  have htgtJ : (fun w : ℂ ↦ (bb.val.component v).structure D J (w : OnePoint ℂ)) =
      fun _ y ↦ (V4.potentialProductStructure (Dart E)).toEndomorphism y := by
    rw [hv]
    funext ζ y
    change (J l).toEndomorphism y = _
    rw [hJ]
  rw [hsrc, hsrcJ, htgt, htgtJ]
  exact memberDiscWindowDataConverges G φ a F aL P s _ r _ t₀ ht₀
    (uniqueDiffOn_smoothBuildingLocus_disc hv) hcol

/-- **Fit (D2).** The same clause along the explicit boundary windows, with no hypothesis on the
gauges, for a disc vertex with a node flag at `1`. -/
theorem discVertex_equationConverges_boundaryWindow (P : OrdinaryStageFamily G φ a F aL)
    (s : Finset E) {O : Type} {L : O → Set Mₛ} (D : NativeInterface.Geometry (form := ωₛ) L)
    (J : O → SmoothAlmostComplexStructure Iₛ Mₛ) {l₀ l₁ : O} (hP : UnaryStripData D l₀ l₁)
    (hpair : D.pairData l₀ l₁ = P.data s)
    {x : ∀ i : Fin 1,
      D.Generators ((![l₀, l₁] : Fin 2 → O) i.castSucc) ((![l₀, l₁] : Fin 2 → O) i.succ)}
    {z : D.Generators ((![l₀, l₁] : Fin 2 → O) 0) ((![l₀, l₁] : Fin 2 → O) (Fin.last 1))}
    (u : ℕ → D.Configurations ![l₀, l₁] x z) (bb : ParametrizedBuilding D J)
    (v : Fin (bb.val.edges + 1)) {l : O} (hJ : J l = V4.potentialProductStructure (Dart E))
    (hv : ∃ w : Floer.HolomorphicDisc Iₛ (L l) (J l), bb.val.component v = .disc l w)
    (hflag : (1 : ℂ) ∈ nodeFlags bb v) (σ εs : ℕ → ℝ) (hε : ∀ m, 0 < εs m)
    (hε0 : Tendsto εs atTop (𝓝 0)) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    EquationConverges (I := Iₛ)
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1))
      (fun m w ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure w).toEndomorphism)
      ((bb.val.component v).oneForm D J)
      (fun w ↦ (bb.val.component v).structure D J (w : OnePoint ℂ))
      (fun m ↦ boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (εs m))
      (smoothBuildingLocus D J bb v) := by
  obtain ⟨ud, hv'⟩ := hv
  exact discVertex_equationConverges G φ a F aL P s D J hP hpair u bb v hJ ⟨ud, hv'⟩ _ ht₀
    (boundaryWindowsCollapse _ σ εs t₀ _ ht₀ hε hε0 (smoothBuildingLocus_disc_subset hv' hflag)
      (uniqueDiffOn_smoothBuildingLocus_disc hv'))

end Members

end JainFirst.Unconditional.DiscWindowData
