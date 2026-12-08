module

public import JainFirst.Unconditional.DiscGaugeClauses.Main
public import JainFirst.Unconditional.DiscWindowData.ConsumerFit

/-!
# Consumer fit: one `ParametrizedConverges` for a minimal-disc building

Blueprint action `ordinary-low-dimensional-compactification--disc-gauge-clauses`.

* `one_mem_nodeFlags_discBuilding`: the disc vertex of a minimal-disc building carries the node flag
  `1` (`DiscWindowData.nodeFlags`), the hypothesis of the sibling equation clause
  `discVertex_equationConverges_boundaryWindow`; `nodeFlags_discBuilding_zero`,
  `nodeFlags_discBuilding_one`: the node flags of both vertices.
* `buildingLocus_discBuilding_root`, `smoothBuildingLocus_discBuilding_root`: the loci of the root are
  the punctured disc of `d′` minus the flag `q`; `buildingLocus_discBuilding_disc`,
  `smoothBuildingLocus_discBuilding_disc`: the loci of the disc vertex are the closed disc minus `1`.
* `parametrizedConverges_discBuilding`: with the gauges `discBuildingGauges u d′ c σ t₀ ε`, the five
  remaining clauses of `ParametrizedConverges` (map, smooth, equation, energy, class; they belong to
  other actions and are hypotheses here) and `gaugeClauses_discBuilding` give
  `ParametrizedConverges D J X x z u b`: the minimal-disc counterpart of
  `parametrizedConverges_stripChain`.
* `discBuilding_equationConverges_disc`: in the graph application the sibling
  `discVertex_equationConverges_boundaryWindow` supplies the equation clause at the disc vertex for the
  same gauge `discBuildingGauges u d′ c σ t₀ ε 1`.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscGaugeClauses

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscWindowData
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Building

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {X : Fin 2 → O} {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last 1))} {d' : PolygonDomain 1}
  {w : FilledPolygon (D.expand 1 X d') (L ∘ FloerGeometry.sideLabels X) (D.endPaths X x z)}
  {l : O} {δ : HolomorphicDisc I (L l) (J l)}
  {comp : Fin 2 → BuildingComponent D J} {parent : Fin 1 → Fin 2} {link : Fin 1 → BuildingLink}

/-- **The disc vertex carries the node flag `1`.** -/
theorem one_mem_nodeFlags_discBuilding
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J) {p : OnePoint ℂ}
    (hlink : link 0 = .node p ((1 : ℂ) : OnePoint ℂ)) :
    (1 : ℂ) ∈ nodeFlags ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 :=
  ⟨0, p, ((1 : ℂ) : OnePoint ℂ), hlink, Or.inr ⟨rfl, rfl⟩⟩

/-- The node flags of the root: the flag `q` only. -/
theorem nodeFlags_discBuilding_zero
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J) {q : ℂ}
    (hlink : link 0 = .node (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) :
    nodeFlags ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 = {q} := by
  have hpar := parent_eq_zero_of_valid hvalid
  ext v
  constructor
  · rintro ⟨e, p', q', he, h⟩
    obtain rfl : e = 0 := Subsingleton.elim _ _
    change link 0 = _ at he
    rw [hlink] at he
    obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj he
    rcases h with ⟨-, hv⟩ | ⟨h, -⟩
    · exact OnePoint.coe_injective hv
    · exact absurd h (Fin.succ_ne_zero _)
  · intro hv
    rw [mem_singleton_iff.1 hv]
    exact ⟨0, (q : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), hlink, Or.inl ⟨hpar, rfl⟩⟩

/-- The node flags of the disc vertex: the point `1` only. -/
theorem nodeFlags_discBuilding_one
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J) {p : OnePoint ℂ}
    (hlink : link 0 = .node p ((1 : ℂ) : OnePoint ℂ)) :
    nodeFlags ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 = {1} := by
  have hpar := parent_eq_zero_of_valid hvalid
  ext v
  constructor
  · rintro ⟨e, p', q', he, h⟩
    obtain rfl : e = 0 := Subsingleton.elim _ _
    change link 0 = _ at he
    rw [hlink] at he
    obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj he
    rcases h with ⟨h, -⟩ | ⟨-, hv⟩
    · change parent 0 = 1 at h
      rw [hpar] at h
      exact absurd h (by decide)
    · exact OnePoint.coe_injective hv
  · intro hv
    rw [mem_singleton_iff.1 hv]
    exact one_mem_nodeFlags_discBuilding hvalid hlink

/-- **Loci of the root**: the building locus is the punctured disc of `d′` minus the flag `q`. -/
theorem buildingLocus_discBuilding_root
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp0 : comp 0 = .main 1 X x z d' w) {q : ℂ}
    (hlink : link 0 = .node (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) :
    buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 =
      (fun v : ℂ ↦ (v : OnePoint ℂ)) '' (d'.surface \ {q}) := by
  rw [buildingLocus_discBuilding_zero hvalid hcomp0 hlink, image_sdiff OnePoint.coe_injective,
    image_singleton]

/-- **Loci of the root**: the smooth locus is the punctured disc of `d′` minus the flag `q`. -/
theorem smoothBuildingLocus_discBuilding_root
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp0 : comp 0 = .main 1 X x z d' w) {q : ℂ}
    (hlink : link 0 = .node (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) :
    smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 = d'.surface \ {q} := by
  rw [smoothBuildingLocus_discBuilding_zero hvalid hcomp0 hlink]
  ext v
  exact and_congr_right fun _ ↦ OnePoint.coe_injective.ne_iff

/-- **Loci of the disc vertex**: the building locus is the closed disc minus `1`. -/
theorem buildingLocus_discBuilding_disc
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp1 : comp 1 = .disc l δ) {p : OnePoint ℂ}
    (hlink : link 0 = .node p ((1 : ℂ) : OnePoint ℂ)) :
    buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 =
      (fun v : ℂ ↦ (v : OnePoint ℂ)) '' (closedDisc \ {1}) := by
  rw [buildingLocus_discBuilding_one hvalid hcomp1 hlink, image_sdiff OnePoint.coe_injective,
    image_singleton]

/-- **Loci of the disc vertex**: the smooth locus is the closed disc minus `1`. -/
theorem smoothBuildingLocus_discBuilding_disc
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp1 : comp 1 = .disc l δ) {p : OnePoint ℂ}
    (hlink : link 0 = .node p ((1 : ℂ) : OnePoint ℂ)) :
    smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 = closedDisc \ {1} := by
  rw [smoothBuildingLocus_discBuilding_one hvalid hcomp1 hlink]
  ext v
  exact and_congr_right fun _ ↦ OnePoint.coe_injective.ne_iff

/-- **Assembly: the minimal-disc counterpart of `parametrizedConverges_stripChain`.** With the gauges
`discBuildingGauges u d′ c σ t₀ ε`, the map, smooth, equation, energy and class clauses of
`ParametrizedConverges` (hypotheses `hmap`, `hsmooth`, `hequation`, `henergy`, `hclass`: they belong
to other actions) together with `gaugeClauses_discBuilding` give the full convergence of `u` to the
minimal-disc building. -/
theorem parametrizedConverges_discBuilding (u : ℕ → D.Configurations X x z)
    (hcomp0 : comp 0 = .main 1 X x z d' w) (hcomp1 : comp 1 = .disc l δ) {s t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hlink : link 0 = .node (unaryFullStripChart d' (s, t₀) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (c σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s))
    (hmap : ∀ v, AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component v)).map D J)
      (discBuildingGauges u d' c σ t₀ ε v)
      (buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ v))
    (hsmooth : ∀ v, ∀ K : Set ℂ, IsCompact K →
      K ⊆ smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ v →
      (∀ e, ∀ p q, (⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.link e =
          .node p q →
        ((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.parent e = v →
          p ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) ∧
        (e.succ = v → q ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K)) →
      ∀ y : M, (∀ w ∈ K,
        ((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component v).map D J
          (w : OnePoint ℂ) ∈ (extChartAt I y).source) → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun m ↦ iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y ((u m).val.2.solution.toFun
              (((discBuildingGauges u d' c σ t₀ ε v m) (w : OnePoint ℂ)).elim 0 id)))
              (smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ v))
          (iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y
              (((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component
                v).map D J (w : OnePoint ℂ)))
              (smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ v))
          atTop K)
    (hequation : ∀ v, EquationConverges
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 X (u m).val.1))
      (fun m w ↦ ((D.polygonData 1 X (u m).val.1).complexStructure w).toEndomorphism)
      (((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component v).oneForm D J)
      (fun w ↦ ((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component
        v).structure D J (w : OnePoint ℂ))
      (discBuildingGauges u d' c σ t₀ ε v)
      (smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ v))
    (henergy : Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
      (𝓝 (ParametrizedBuilding.energy D J ⟨⟨1, comp, parent, link⟩, hvalid⟩)))
    (hclass : ∀ᶠ m in atTop, D.configurationClass X x z (u m) =
      ParametrizedBuilding.class D J ⟨⟨1, comp, parent, link⟩, hvalid⟩) :
    ParametrizedConverges D J X x z u ⟨⟨1, comp, parent, link⟩, hvalid⟩ :=
  (parametrizedConverges_iff_gaugeClauses D J X x z u _).2
    ⟨discBuildingGauges u d' c σ t₀ ε, hmap,
      gaugeClauses_discBuilding u hcomp0 hcomp1 ht₀ hlink hvalid c σ ε hε hε0 hs, hsmooth,
      hequation, henergy, hclass⟩

end Building

/-! ### The equation clause at the disc vertex in the graph application -/

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {εF : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily εF) (aL : JainFirst.Analysis.HilbertParameters)

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "ωₛ" => sphereProductForm (Dart E)

/-- **Fit with the sibling equation clause.** In the graph application (`J l` the round structure,
unary data of `D` on `(l₀, l₁)` those of the stage datum `P.data S`), the sibling
`discVertex_equationConverges_boundaryWindow` gives the equation clause of `ParametrizedConverges` at
the disc vertex of a minimal-disc building for the gauge `discBuildingGauges u d′ c σ t₀ ε 1` of this
lane. -/
theorem discBuilding_equationConverges_disc (P : OrdinaryStageFamily G φ a F aL) (S : Finset E)
    {O : Type} {L : O → Set Mₛ} (D : NativeInterface.Geometry (form := ωₛ) L)
    (J : O → SmoothAlmostComplexStructure Iₛ Mₛ) {l₀ l₁ : O} (hP : UnaryStripData D l₀ l₁)
    (hpair : D.pairData l₀ l₁ = P.data S)
    {x : ∀ i : Fin 1,
      D.Generators ((![l₀, l₁] : Fin 2 → O) i.castSucc) ((![l₀, l₁] : Fin 2 → O) i.succ)}
    {z : D.Generators ((![l₀, l₁] : Fin 2 → O) 0) ((![l₀, l₁] : Fin 2 → O) (Fin.last 1))}
    (u : ℕ → D.Configurations ![l₀, l₁] x z) {l : O} {δ : HolomorphicDisc Iₛ (L l) (J l)}
    (hJ : J l = V4.potentialProductStructure (Dart E))
    {comp : Fin 2 → BuildingComponent D J} {parent : Fin 1 → Fin 2}
    {link : Fin 1 → BuildingLink} (hcomp1 : comp 1 = .disc l δ) {p : OnePoint ℂ}
    (hlink : link 0 = .node p ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (d' : PolygonDomain 1) (c σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    EquationConverges (I := Iₛ)
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1))
      (fun m w ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure w).toEndomorphism)
      (((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component 1).oneForm D J)
      (fun w ↦ ((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component
        1).structure D J (w : OnePoint ℂ))
      (discBuildingGauges u d' c σ t₀ ε 1)
      (smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1) :=
  discVertex_equationConverges_boundaryWindow G φ a F aL P S D J hP hpair u
    ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 hJ ⟨δ, hcomp1⟩ (one_mem_nodeFlags_discBuilding hvalid hlink)
    σ ε hε hε0 ht₀

end Members

end JainFirst.Unconditional.DiscGaugeClauses
