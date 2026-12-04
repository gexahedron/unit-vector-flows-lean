module

public import JainFirst.Unconditional.EquationPassage.Main
public import JainFirst.Unconditional.EquationData.ConsumerFit
public import JainFirst.Unconditional.Extraction.StripChainConvergence
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
public import JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Native

/-!
# Consumer fit of `equation-convergence`

* `principalLimit_comp`, `windowEnergySmall_comp`: both the hypothesis and the conclusion of the action
  are stable under subsequences (for the simultaneous extraction of all levels in `ordered-levels`).
* `stripJetConverges_of_principalLimit`: a principal limit on the whole closed strip (`Z = ∅`) gives the
  strip-coordinate jets `StripJetConverges` (`Extraction/LevelChartConvergence.lean:185`) of any maps
  equal on the closed strip to the translated strips and to the limit.
* `levelStripMap_eqOn_shift`: for a native geometry with the actual unary marked data, the level map of
  a unary configuration in translated strip coordinates is the complex map of the longitudinal shift of
  its converted Floer strip (`unaryConfigurationStrip_readback`).
* `principalLevel_clauses`: for every member `P`, with the threshold of the action, a sequence of unary
  configurations of a native geometry whose pair datum is `P.data s` and whose branes are the stage
  branes, and a limit level that is an actual unary configuration at a building vertex: no
  concentration of the converted translated strips on the closed strip and C⁰ convergence of the level
  maps give `StripJetConverges`, hence (`allChartMapConverges_of_stripJet`) the map clause of
  `ParametrizedConverges` for the level gauges `levelGauge (dseq m) d' (c m)`, its affine smooth clause
  (`affine_of_allChartMapConverges`), and, with `principalVertex_equationConverges`
  (`equation-convergence--physical-data`), its equation clause at that vertex. The geometry bridge
  (actual marked data, `pairData = P(s)`, stage branes) is a hypothesis of the consumer, as in the
  physical-data action.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.StripCompactness JainFirst.Unconditional.Extraction
  JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord A L₀ L₁}

theorem tendstoLocallyUniformlyOn_comp_tendsto {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ℕ → α → β} {f : α → β} {s : Set α} (h : TendstoLocallyUniformlyOn F f atTop s)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TendstoLocallyUniformlyOn (F ∘ σ) f atTop s := by
  intro W hW z hz
  obtain ⟨t, ht, hloc⟩ := h W hW z hz
  exact ⟨t, ht, hσ.eventually hloc⟩

/-- The hypothesis of the action passes to subsequences. -/
theorem windowEnergySmall_comp {δ : ℝ} {w : ℕ → Strip A x y} {Z : Finset ℂ}
    (h : WindowEnergySmall δ w Z) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    WindowEnergySmall δ (w ∘ σ) Z := fun z hz ↦
  (h z hz).imp fun _ hr ↦ ⟨hr.1, hσ.eventually hr.2⟩

/-- A principal limit stays a principal limit along every subsequence. -/
theorem principalLimit_comp {w : ℕ → Strip A x y} {Z : Finset ℂ} {v : ℂ → M}
    (h : PrincipalLimit A L₀ L₁ w Z v) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    PrincipalLimit A L₀ L₁ (w ∘ σ) Z v :=
  ⟨tendstoLocallyUniformlyOn_comp_tendsto h.1 hσ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun p k ↦ tendstoLocallyUniformlyOn_comp_tendsto (h.2.2.2.2.2 p k) hσ⟩

/-- **Fit 1.** A principal limit on the whole closed strip gives `StripJetConverges` for any maps equal
on the closed strip to the translated strips and to the limit. -/
theorem stripJetConverges_of_principalLimit {w : ℕ → Strip A x y} {v : ℂ → M}
    (h : PrincipalLimit A L₀ L₁ w ∅ v) {F : ℕ → ℂ → M} {F₀ : ℂ → M}
    (hF : ∀ m, EqOn (F m) (w m).complexMap complexStrip) (hF₀ : EqOn F₀ v complexStrip) :
    StripJetConverges (I := I) F F₀ := by
  have hS : complexStrip \ ((∅ : Finset ℂ) : Set ℂ) = complexStrip := by
    rw [Finset.coe_empty, sdiff_empty]
  refine ⟨fun K hK hKS ↦ ?_, fun K hK hKS p hp k ↦ ?_⟩
  · have h1 := h.1
    rw [hS] at h1
    have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (h1.mono hKS)
    exact (h2.congr (Eventually.of_forall fun m z hz ↦ (hF m (hKS hz)).symm)).congr_right
      fun z hz ↦ (hF₀ (hKS hz)).symm
  · have h1 := h.2.2.2.2.2 p k
    rw [hS] at h1
    have hKsub : K ⊆ complexStrip ∩ v ⁻¹' (extChartAt I p).source := fun z hz ↦
      ⟨hKS hz, by rw [mem_preimage, ← hF₀ (hKS hz)]; exact hp z hz⟩
    have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (h1.mono hKsub)
    refine (h2.congr (Eventually.of_forall fun m z hz ↦ ?_)).congr_right fun z hz ↦ ?_
    · exact iteratedFDerivWithin_congr (fun q hq ↦ congrArg (extChartAt I p) (hF m hq).symm)
        (hKS hz) k
    · exact iteratedFDerivWithin_congr (fun q hq ↦ congrArg (extChartAt I p) (hF₀ hq).symm)
        (hKS hz) k

end General

section Native

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : NativeInterface.Geometry (form := form) L)
  {a b : O}

/-- The level map of a unary configuration in translated strip coordinates is the complex map of the
longitudinal shift of its converted Floer strip, on the closed strip. -/
theorem levelStripMap_eqOn_shift (input output : D.Generators a b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (u : D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℝ) :
    EqOn (levelStripMap u.val.2.solution.toFun u.val.1 c)
      (((unaryConfigurationStrip D a b input output hData u).val.longitudinalShift c).complexMap)
      complexStrip := by
  intro z hz
  have hrb := (unaryConfigurationStrip_readback D a b input output hData u).2.2.2
  have hmem : ((z.re + c, z.im) : ℝ × ℝ) ∈ Floer.closedStrip := hz
  have h := hrb hmem
  simp only [levelStripMap, Strip.complexMap, Function.comp_apply, Strip.longitudinalShift_map,
    stripMap_compactStripShift, Complex.equivRealProdCLM_apply]
  exact h.symm

/-- The actual unary marked data give the named fact `UnaryStripData`. -/
theorem unaryStripData_of_actualMarkedData
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩) :
    UnaryStripData D a b := fun d ↦ congrArg Sigma.fst (hData d)

end Native

section Members

open JainFirst.Pairwise JainFirst.Floer.V4 JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.EquationData

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)

/-- **Fit 2 (native principal level).** For every member `P` there is one threshold such that, for
every stage `s`, every native geometry with the actual unary marked data, pair datum `P.data s` and the
two stage branes, every sequence of unary configurations `u m`, every limit level that is an actual
unary configuration `v₀` sitting at a vertex of a building, and every centre sequence `c`: if the
converted translated strips have no concentration on the closed strip and the level maps converge
uniformly on compacts of the closed strip, then the strip-coordinate jets converge, and the map clause,
the affine smooth clause and the equation clause of `ParametrizedConverges` hold at that vertex for the
level gauges. -/
theorem principalLevel_clauses (P : OrdinaryStageFamily G φ a F aL) :
    ∃ δ > 0, ∀ (s : Finset E) {O : Type} {L : O → Set Mₛ}
      (D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L)
      (J : O → SmoothAlmostComplexStructure Iₛ Mₛ) {l₀ l₁ : O}
      (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
        ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
          explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
      (_hpair : D.pairData l₀ l₁ = P.data s) (_hL₀ : L l₀ = G.vertexConstraint)
      (_hL₁ : L l₁ = edgeStage s)
      {input output input' output' : D.Generators l₀ l₁}
      (u : ℕ → D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ input) output)
      (v₀ : D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ input') output')
      (bb : ParametrizedBuilding D J) (vtx : Fin (bb.val.edges + 1))
      (_hv : bb.val.component vtx =
        .main 1 ![l₀, l₁] (unaryInputs D l₀ l₁ input') output' v₀.val.1 v₀.val.2)
      (c : ℕ → ℝ),
      WindowEnergySmall δ (fun m ↦
        (unaryConfigurationStrip D l₀ l₁ input output hData (u m)).val.longitudinalShift (c m)) ∅ →
      TendstoLocallyUniformlyOn
        (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
        (levelStripMap v₀.val.2.solution.toFun v₀.val.1 0) atTop complexStrip →
      StripJetConverges (I := Iₛ)
          (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
          (levelStripMap v₀.val.2.solution.toFun v₀.val.1 0) ∧
        AllChartMapConverges (I := Iₛ)
          (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
          ((bb.val.component vtx).map D J) (fun m ↦ levelGauge (u m).val.1 v₀.val.1 (c m))
          ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' v₀.val.1.surface) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ v₀.val.1.surface → ∀ y : Mₛ,
          (∀ w ∈ K, v₀.val.2.solution.toFun w ∈ (extChartAt Iₛ y).source) → ∀ k : ℕ,
          TendstoUniformlyOn
            (fun m ↦ iteratedFDerivWithin ℝ k (fun w : ℂ ↦ extChartAt Iₛ y
              ((u m).val.2.solution.toFun
                (((levelGauge (u m).val.1 v₀.val.1 (c m)) (w : OnePoint ℂ)).elim 0 id)))
              v₀.val.1.surface)
            (iteratedFDerivWithin ℝ k (fun w : ℂ ↦ extChartAt Iₛ y (v₀.val.2.solution.toFun w))
              v₀.val.1.surface) atTop K) ∧
        EquationConverges (I := Iₛ)
          (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1))
          (fun m w ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure w).toEndomorphism)
          ((bb.val.component vtx).oneForm D J)
          (fun w ↦ (bb.val.component vtx).structure D J (w : OnePoint ℂ))
          (fun m ↦ levelGauge (u m).val.1 v₀.val.1 (c m))
          (smoothBuildingLocus D J bb vtx) := by
  obtain ⟨δ₀, hδ₀, C, hC, hsmall⟩ := member_smallEnergyGradient G φ P
  refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
  intro s O L D J l₀ l₁ hData hpair hL₀ hL₁ input output input' output' u v₀ bb vtx hv c hwin hC0
  -- the small-energy estimate for the pair datum of the geometry
  have hsm : SmallEnergyGradient (D.pairData l₀ l₁) (L l₀) (L l₁)
      (sphereProductInclusion (Dart E)) δ₀ C := by
    rw [hpair, hL₀, hL₁]
    exact hsmall s
  have hAt := stageEquationPassageAt G φ s hL₀ hL₁ hδ₀ hC hsm
  set w : ℕ → Strip (D.pairData l₀ l₁) input output := fun m ↦
    (unaryConfigurationStrip D l₀ l₁ input output hData (u m)).val.longitudinalShift (c m)
  have hlev (m : ℕ) : EqOn (levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
      (w m).complexMap complexStrip :=
    levelStripMap_eqOn_shift D input output hData (u m) (c m)
  have hS : complexStrip \ ((∅ : Finset ℂ) : Set ℂ) = complexStrip := by
    rw [Finset.coe_empty, sdiff_empty]
  have hval : TendstoLocallyUniformlyOn (fun m ↦ (w m).complexMap)
      (levelStripMap v₀.val.2.solution.toFun v₀.val.1 0) atTop
      (complexStrip \ ((∅ : Finset ℂ) : Set ℂ)) := by
    rw [hS]
    exact hC0.congr fun m z hz ↦ hlev m hz
  have hlim := (hAt input output w ∅ hwin).1 _ hval
  have hjet := stripJetConverges_of_principalLimit hlim hlev (fun _ _ ↦ rfl)
  have hmap := allChartMapConverges_of_stripJet (I := Iₛ)
    (fun m ↦ (u m).val.2.solution.toFun) (fun m ↦ (u m).val.1) c v₀.val.2.solution.toFun v₀.val.1
    (fun m ↦ (u m).val.2.solution.smooth) v₀.val.2.solution.smooth hjet
  have hcomp : (bb.val.component vtx).map D J =
      fun w ↦ w.elim (v₀.val.2.solution.toFun 0) v₀.val.2.solution.toFun := by
    rw [hv]
    rfl
  refine ⟨hjet, hcomp ▸ hmap, fun K hK hKS y hy k ↦ ?_, ?_⟩
  · exact affine_of_allChartMapConverges (f := fun m ↦ (u m).val.2.solution.toFun)
      (g := v₀.val.2.solution.toFun)
      (fun m z hz ↦ levelGauge_coe_eq_affineRead _ _ _ hz) hmap K hK hKS y hy k
  · exact principalVertex_equationConverges P s D J (unaryStripData_of_actualMarkedData D hData)
      hpair u bb vtx v₀.val.1 ⟨_, _, _, hv⟩ c

end Members

end JainFirst.Unconditional.EquationPassage
