module

public import JainFirst.Unconditional.Extraction.StripChainExtraction
public import JainFirst.Unconditional.NativeStripChainConvergence.CoordinateJets
public import JainFirst.Unconditional.NativeStripChainConvergence.RelativeClass
public import JainFirst.Unconditional.NativeStripConvergence.Carriers
public import JainFirst.Unconditional.NativeStripConvergence.FaceReading
public import JainFirst.Unconditional.NativeStripConvergence.Transfer
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

/-!
# Broken-collar full convergence: the generic bridge at a broken face

Blueprint action `collar-coverage--broken-collar-full-convergence`, generic part.

For a native geometry `D` whose unary marked data at `(a, b)` are the explicit strip data, the
published face building of the pair-level member `(mid, q₀, q₁)` is
`positiveFaceBuilding … (isolatedFace hData d hLa hLb mid q₀ q₁)`; by
`positiveFaceBuilding_unaryFace` it is the class of the two-level strip chain whose levels are the
orbit representatives of the two rigid points.

`fullConverges_isolatedFace_of_chartJets`: let `uL ∈ q₀` (`mid → output`) and `uR ∈ q₁`
(`input → mid`) be nonstationary representatives and `w m` strips from `input` to `output`. If the
translates `w m (· - R m)` and `w m (· + R m)` converge to `uL` and `uR` in every chart derivative on
compact windows of the closed strip (`ChartJets`, the form of the coherent physical-jet theorems),
`R m → ∞`, the energies converge to `E(uL) + E(uR)` and eventually the class of `w m` is the sum of
the two classes, then every sequence of native configurations whose native strips have the maps of
`w m` `FullConverges` to that face building.

The proof applies the shared chain bridge `fullConverges_stripChain_of_stripJet` to the orbit
representatives. Their native strips are translates of `uL`, `uR` (same class in the translation
quotient), so the two chain centres are `-R m + α` and `R m + β` for the two fixed translation
offsets `α`, `β`; the jets are moved through these fixed translations. Values converge in `M`
because chart convergence of order zero does on a compact manifold with `TwoPointCharts`
(`tendstoUniformlyOn_of_chartwise`).
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Unconditional.NativeStripChainConvergence
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open JainFirst.Floer.UnaryStrip JainFirst.StripCompactness
open scoped BigOperators ContDiff Manifold Topology Pointwise

namespace JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Jets

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [MetricSpace M] [ChartedSpace H M]

/-- Convergence of a sequence of maps of the real closed strip in every chart derivative, of every
order, uniformly on every compact window that the limit maps into the chart source. This is the
form in which the coherent physical-jet theorems state their conclusions. -/
def ChartJets (F : ℕ → ℝ × ℝ → M) (g : ℝ × ℝ → M) : Prop :=
  ∀ (x : M) (s : Set (ℝ × ℝ)), IsCompact s → s ⊆ closedStrip ∩ g ⁻¹' (extChartAt I x).source →
    ∀ k : ℕ, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ F n) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I x ∘ g) closedStrip) atTop s

variable {I}

/-- The closed strip is closed. -/
theorem isClosed_closedStrip : IsClosed (closedStrip : Set (ℝ × ℝ)) :=
  isClosed_Icc.preimage continuous_snd

/-- A longitudinal translation preserves the closed strip. -/
theorem vadd_closedStrip (α : ℝ) : ((α, (0 : ℝ)) : ℝ × ℝ) +ᵥ closedStrip = closedStrip := by
  ext z
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  simp [closedStrip]

/-- **Values from charts.** On a compact manifold with `TwoPointCharts`, chart convergence of order
zero gives uniform convergence in the metric of `M` on every compact subset of the closed strip. -/
theorem tendstoUniformlyOn_of_chartJets [CompactSpace M] (hTP : TwoPointCharts I M)
    {F : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → M} (hg : ContinuousOn g closedStrip)
    (h : ChartJets I F g) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKS : K ⊆ closedStrip) :
    TendstoUniformlyOn F g atTop K := by
  refine tendstoUniformlyOn_of_chartwise hTP hg (fun K' hK'A hK' y hy ↦ ?_) hK hKS
  have h0 := h y K' hK' (fun z hz ↦ ⟨hK'A hz, hy z hz⟩) 0
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  filter_upwards [h0 ε hε] with n hn z hz
  simpa using hn z hz

/-- **Fixed longitudinal translation.** Chart jets survive the translation `z ↦ z + (α, 0)` of the
variable. -/
theorem chartJets_translate {F : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → M} (h : ChartJets I F g) (α : ℝ) :
    ChartJets I (fun n z ↦ F n (z + (α, 0))) (fun z ↦ g (z + (α, 0))) := by
  intro x s hs hsub k
  set a : ℝ × ℝ := (α, 0) with ha
  have hs' : IsCompact ((· + a) '' s) := hs.image (continuous_id.add continuous_const)
  have hsub' : (· + a) '' s ⊆ closedStrip ∩ g ⁻¹' (extChartAt I x).source := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, (hsub hz).2⟩
    have h1 : z ∈ closedStrip := (hsub hz).1
    change (z + a).2 ∈ Icc (0 : ℝ) 1
    simpa [ha] using h1
  have h1 := ((h x _ hs' hsub' k).comp (· + a)).mono (subset_preimage_image (· + a) s)
  have hder (G : ℝ × ℝ → M) (z : ℝ × ℝ) :
      iteratedFDerivWithin ℝ k (extChartAt I x ∘ G) closedStrip (z + a) =
        iteratedFDerivWithin ℝ k (extChartAt I x ∘ fun z ↦ G (z + a)) closedStrip z := by
    rw [show (extChartAt I x ∘ fun z ↦ G (z + a)) = fun z ↦ (extChartAt I x ∘ G) (z + a) from rfl,
      iteratedFDerivWithin_comp_add_right, ha, vadd_closedStrip]
  refine (h1.congr (Eventually.of_forall fun n z _ ↦ ?_)).congr_right (fun z _ ↦ ?_)
  · exact hder (F n) z
  · exact hder g z

/-- `StripJetConverges` only depends on the maps on the closed strip. -/
theorem stripJetConverges_transferOn {F G : ℕ → ℂ → M} {F₀ G₀ : ℂ → M}
    (h : StripJetConverges (I := I) F F₀)
    (hFG : ∀ n, EqOn (F n) (G n) complexStrip) (h₀ : EqOn F₀ G₀ complexStrip) :
    StripJetConverges (I := I) G G₀ := by
  constructor
  · intro K hK hKS
    exact ((h.1 K hK hKS).congr (Eventually.of_forall fun n z hz ↦ hFG n (hKS hz))).congr_right
      (fun z hz ↦ h₀ (hKS hz))
  · intro K hK hKS x hx k
    have hx' (z : ℂ) (hz : z ∈ K) : F₀ z ∈ (extChartAt I x).source := by
      rw [h₀ (hKS hz)]; exact hx z hz
    refine ((h.2 K hK hKS x hx' k).congr (Eventually.of_forall fun n z hz ↦ ?_)).congr_right
      (fun z hz ↦ ?_)
    · exact iteratedFDerivWithin_congr (fun w hw ↦ congrArg (extChartAt I x) (hFG n hw)) (hKS hz) k
    · exact iteratedFDerivWithin_congr (fun w hw ↦ congrArg (extChartAt I x) (h₀ hw)) (hKS hz) k

/-- **One level.** If the level maps of a sequence of unary solutions at the centres `c m`, read in
real strip coordinates, are `F m`, the level map of a limit solution is `g`, and `F → g` in every
chart derivative, then the level maps converge in the sense of `StripJetConverges` (the level input
of `fullConverges_stripChain_of_stripJet`). -/
theorem stripJetConverges_level [CompactSpace M] (hTP : TwoPointCharts I M)
    {sol : ℕ → ℂ → M} {dom : ℕ → PolygonDomain 1} {c : ℕ → ℝ} {sol₀ : ℂ → M}
    {dom₀ : PolygonDomain 1} {F : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → M}
    (hF : ∀ m, ∀ z ∈ closedStrip, sol m (unaryFullStripChart (dom m) (z.1 + c m, z.2)) = F m z)
    (hg : ∀ z ∈ closedStrip, sol₀ (unaryFullStripChart dom₀ z) = g z)
    (hgc : ContinuousOn g closedStrip) (hjet : ChartJets I F g) :
    StripJetConverges (I := I) (fun m ↦ levelStripMap (sol m) (dom m) (c m))
      (levelStripMap sol₀ dom₀ 0) := by
  have hval : TendstoLocallyUniformlyOn F g atTop closedStrip := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x _ ↦
      ⟨closedStrip ∩ closedBall x 1, inter_mem_nhdsWithin _ (closedBall_mem_nhds x one_pos), ?_⟩
    exact tendstoUniformlyOn_of_chartJets hTP hgc hjet
      ((isCompact_closedBall x 1).inter_left isClosed_closedStrip) inter_subset_left
  have hreal := stripJetConverges_of_realStripJets (I := I) hval hjet
  refine stripJetConverges_transferOn hreal (fun m z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hz' : ((z.re, z.im) : ℝ × ℝ) ∈ closedStrip := hz
    simpa only [levelStripMap, Function.comp_apply, Complex.equivRealProdCLM_apply] using
      (hF m _ hz').symm
  · have hz' : ((z.re, z.im) : ℝ × ℝ) ∈ closedStrip := hz
    simpa only [levelStripMap, Function.comp_apply, Complex.equivRealProdCLM_apply, add_zero] using
      (hg _ hz').symm

end Jets

section Face

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- Two strips with the same map have the same energy. -/
theorem strip_energy_eq_of_map_eq {A : StripData form} {L₀ L₁ : Set M}
    {i o : HamiltonianChord A L₀ L₁} (u v : Strip A i o) (h : u.map = v.map) :
    u.energy = v.energy :=
  u.energy_eq_of_translation v 0 fun s t ↦ by rw [add_zero, h]

/-- Two nonstationary strips of the same class in the translation quotient differ by a fixed
longitudinal translation. -/
theorem exists_translation_of_stripPoint_eq {A : StripData form} {L₀ L₁ : Set M}
    {i o : HamiltonianChord A L₀ L₁} {u v : {w : Strip A i o // w.Nonstationary}}
    (h : stripPoint A i o u = stripPoint A i o v) :
    ∃ α : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      u.val.map (stripParameter s, t) = v.val.map (stripParameter (s + α), t) := by
  unfold NativeInterface.V2.stripPoint at h
  exact Quotient.exact h

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)

include hData in
/-- The named fact `UnaryStripData` at `(a, b)` from the marked data at `(a, b)`. -/
theorem unaryStripData_of_hData : UnaryStripData D a b := fun d ↦ by
  have h := congrArg Sigma.fst (hData d)
  exact h

/-- The native strip of the orbit representative of the rigid point of an isolated class is a
translate of every nonstationary strip in that class. -/
theorem exists_translation_orbitRep (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {i o : D.Generators a b} (q : IsolatedStrip i o)
    (u : {w : Strip (D.pairData a b) i o // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) i o u = q.val) :
    ∃ α : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      (unaryConfigurationStrip D a b i o hData
          (orbitRep D (rigidPoint D _ _ _ (rigidOfIsolated hData d hLa hLb q)))).val.map
          (stripParameter s, t) = u.val.map (stripParameter (s + α), t) := by
  apply exists_translation_of_stripPoint_eq
  rw [stripPoint_orbitRep hData i o d hLa hLb, homeomorph_rigidOfIsolated, hu]

/-- **Core theorem: full convergence to the published face building of a broken pair.**

`q₀ : mid → output` and `q₁ : input → mid` are isolated classes with nonstationary representatives
`uL ∈ q₀`, `uR ∈ q₁`; `w m` are strips from `input` to `output` whose translates by `-R m` and
`+R m` converge to `uL` and `uR` in every chart derivative (`R m → ∞`), with converging energies
and eventually additive classes. Then every sequence `u` of native configurations whose native
strips have the maps of the `w m` fully converges to the face building
`positiveFaceBuilding … (isolatedFace hData d hLa hLb mid q₀ q₁)`. -/
theorem fullConverges_isolatedFace_of_chartJets [CompactSpace M] (hTP : TwoPointCharts I M)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1)
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} (mid : D.Generators a b)
    (q₀ : IsolatedStrip mid output) (q₁ : IsolatedStrip input mid)
    (uL : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (uR : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (huL : stripPoint (D.pairData a b) mid output uL = q₀.val)
    (huR : stripPoint (D.pairData a b) input mid uR = q₁.val)
    (w : ℕ → Strip (D.pairData a b) input output) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop)
    (hjetL : ChartJets I (fun m z ↦ stripMap (w m).map (z.1 - R m, z.2)) (stripMap uL.val.map))
    (hjetR : ChartJets I (fun m z ↦ stripMap (w m).map (z.1 + R m, z.2)) (stripMap uR.val.map))
    (henergy : Tendsto (fun m ↦ (w m).energy) atTop (𝓝 (uL.val.energy + uR.val.energy)))
    (hclass : ∀ᶠ m in atTop, (w m).polygonClass = uL.val.polygonClass + uR.val.polygonClass)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output)
    (hu : ∀ m, (unaryConfigurationStrip D a b input output hData (u m)).val.map = (w m).map) :
    FullConverges D J ![a, b] (unaryInputs D a b input) output u
      (positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU
        (isolatedFace hData d hLa hLb mid q₀ q₁)) := by
  change FullConverges D J ![a, b] (unaryInputs D a b input) output u
    (positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU
      (unaryFace mid (rigidOfIsolated hData d hLa hLb q₁) (rigidOfIsolated hData d hLa hLb q₀)))
  rw [positiveFaceBuilding_unaryFace]
  set vO := orbitRep D (rigidPoint D _ _ _ (rigidOfIsolated hData d hLa hLb q₀)) with hvO
  set vI := orbitRep D (rigidPoint D _ _ _ (rigidOfIsolated hData d hLa hLb q₁)) with hvI
  obtain ⟨α, hα⟩ := exists_translation_orbitRep hData d hLa hLb q₀ uL huL
  obtain ⟨β, hβ⟩ := exists_translation_orbitRep hData d hLa hLb q₁ uR huR
  rw [← hvO] at hα
  rw [← hvI] at hβ
  -- the readbacks of the two orbit representatives
  obtain ⟨-, hEO, hCO, hPO⟩ := unaryConfigurationStrip_readback D a b mid output hData vO
  obtain ⟨-, hEI, hCI, hPI⟩ := unaryConfigurationStrip_readback D a b input mid hData vI
  set sO := unaryConfigurationStrip D a b mid output hData vO
  set sI := unaryConfigurationStrip D a b input mid hData vI
  -- the level at the output side
  have hlevelO : StripJetConverges (I := I)
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (-R m + α))
      (levelStripMap vO.val.2.solution.toFun vO.val.1 0) := by
    refine stripJetConverges_level hTP
      (F := fun m z ↦ stripMap (w m).map (z.1 + (-R m + α), z.2)) (g := stripMap sO.val.map)
      (fun m z hz ↦ ?_) (fun z hz ↦ (hPO hz).symm) sO.val.smooth.continuousOn ?_
    · have hz' : ((z.1 + (-R m + α), z.2) : ℝ × ℝ) ∈ closedStrip := hz
      show _ = stripMap (w m).map (z.1 + (-R m + α), z.2)
      rw [← hu m]
      exact ((unaryConfigurationStrip_readback D a b input output hData (u m)).2.2.2 hz').symm
    · have e1 : (fun m (z : ℝ × ℝ) ↦ stripMap (w m).map (z.1 + (-R m + α), z.2)) =
          fun m z ↦ (fun m (z : ℝ × ℝ) ↦ stripMap (w m).map (z.1 - R m, z.2)) m (z + (α, 0)) := by
        funext m z
        simp only [Prod.fst_add, Prod.snd_add, add_zero]
        rw [show z.1 + (-R m + α) = z.1 + α - R m by ring]
      have e2 : stripMap sO.val.map = fun z ↦ stripMap uL.val.map (z + (α, 0)) :=
        funext (stripMap_translate hα)
      rw [e1, e2]
      exact chartJets_translate hjetL α
  -- the level at the input side
  have hlevelI : StripJetConverges (I := I)
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (R m + β))
      (levelStripMap vI.val.2.solution.toFun vI.val.1 0) := by
    refine stripJetConverges_level hTP
      (F := fun m z ↦ stripMap (w m).map (z.1 + (R m + β), z.2)) (g := stripMap sI.val.map)
      (fun m z hz ↦ ?_) (fun z hz ↦ (hPI hz).symm) sI.val.smooth.continuousOn ?_
    · have hz' : ((z.1 + (R m + β), z.2) : ℝ × ℝ) ∈ closedStrip := hz
      show _ = stripMap (w m).map (z.1 + (R m + β), z.2)
      rw [← hu m]
      exact ((unaryConfigurationStrip_readback D a b input output hData (u m)).2.2.2 hz').symm
    · have e1 : (fun m (z : ℝ × ℝ) ↦ stripMap (w m).map (z.1 + (R m + β), z.2)) =
          fun m z ↦ (fun m (z : ℝ × ℝ) ↦ stripMap (w m).map (z.1 + R m, z.2)) m (z + (β, 0)) := by
        funext m z
        simp only [Prod.fst_add, Prod.snd_add, add_zero]
        rw [show z.1 + (R m + β) = z.1 + β + R m by ring]
      have e2 : stripMap sI.val.map = fun z ↦ stripMap uR.val.map (z + (β, 0)) :=
        funext (stripMap_translate hβ)
      rw [e1, e2]
      exact chartJets_translate hjetR β
  refine fullConverges_stripChain_of_stripJet (unaryStripData_of_hData hData) hU
    ![output, mid, input] (faceLevels vO vI) u ![fun m ↦ -R m + α, fun m ↦ R m + β]
    (fun e ↦ ?_) (fun i ↦ ?_) ?_ ?_
  · obtain rfl : e = 0 := Subsingleton.elim _ _
    change Tendsto (fun m ↦ (R m + β) - (-R m + α)) atTop atTop
    have h2 : (fun m ↦ (R m + β) - (-R m + α)) = fun m ↦ 2 * R m + (β - α) := by
      funext m
      ring
    rw [h2]
    exact tendsto_atTop_add_const_right _ _ (hR.const_mul_atTop two_pos)
  · fin_cases i
    · exact hlevelO
    · exact hlevelI
  · have hE : (fun m ↦ (u m).val.2.solution.energy) = fun m ↦ (w m).energy := by
      funext m
      exact ((unaryConfigurationStrip_readback D a b input output hData (u m)).2.1).symm.trans
        (strip_energy_eq_of_map_eq _ _ (hu m))
    have hS : (∑ i, (faceLevels vO vI i).val.2.solution.energy) = uL.val.energy + uR.val.energy := by
      rw [Fin.sum_univ_two]
      change vO.val.2.solution.energy + vI.val.2.solution.energy = _
      rw [← hEO, ← hEI, sO.val.energy_eq_of_translation uL.val α hα,
        sI.val.energy_eq_of_translation uR.val β hβ]
    rw [hE, hS]
    exact henergy
  · filter_upwards [hclass] with m hm
    refine ((unaryConfigurationStrip_readback D a b input output hData (u m)).2.2.1).trans ?_
    rw [Fin.sum_univ_two]
    change _ = D.configurationClass ![a, b] (unaryInputs D a b mid) output vO +
      D.configurationClass ![a, b] (unaryInputs D a b input) mid vI
    rw [hCO, hCI, ← stripClassIntoLabels_eq L a b D, ← stripClassIntoLabels_eq L a b D,
      ← stripClassIntoLabels_eq L a b D, Strip.polygonClass_eq_of_map_eq _ (w m) (hu m), hm,
      map_add, sO.val.polygonClass_eq_of_translation uL.val α hα,
      sI.val.polygonClass_eq_of_translation uR.val β hβ]

end Face

end JainFirst.Unconditional.BrokenCollarFullConvergence
