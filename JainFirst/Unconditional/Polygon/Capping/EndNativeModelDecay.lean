module

public import JainFirst.Unconditional.Polygon.Centre.EndNativeModel
public import JainFirst.Unconditional.Polygon.Capping.EndModelDecay
public import JainFirst.Unconditional.Polygon.Capping.ComplexStructurePath
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonPreferredEndC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! # The graph polygon end model with the explicit deep symbol exported (Lemma 2 of C3)

* `contDiffOn_stripEndChartJetSymbol`, `jetPrincipal_stripEndChartJetSymbol_mul_self`: the chart jet
  symbol of a map smooth on an open part of the strip with values in the chart source is smooth
  there, has identity `∂s` coefficient, and its `∂t` coefficient is a genuine complex structure.
* `exists_roundGraphPolygonEnd_nativeModel_decay`: a copy of
  `Centre.exists_roundGraphPolygonEnd_nativeModel'` that EXPORTS the explicit deep symbol
  `sym = stripEndChartJetSymbol J₀ ψ (chordFlowRawEnd Pair (u ∘ e))`: the invertible model equals it
  a.e. deep, it decays to `stripTailConstantSymbol (c.principal 0)`, it is smooth with a genuine
  complex structure deep, and the intertwining identities hold POINTWISE on the deep open collar. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Unconditional.Polygon.Centre

open JainFirst.NativeInterface JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.NativeInterface.PolygonEndLocalization
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripFibreJetField stripFibreJetField_apply
  stripChartZerothOrder)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  (P : Option Floer.V2.Label → Option Floer.V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (Floer.V2.decoratedLabels G a) (Floer.V2.decoratedLabels G b) → ZMod 2)
  (X : Fin (n+1) → Option Floer.V2.Label)
  (Dsel : FloerGeometry (I := sphereProductModel (Dart E)) (form := sphereProductForm (Dart E))
    (Floer.V2.decoratedLabels G))
  {ends : Fin (n+1) → C(ChordInterval,Dart E → UnitSphere)}
  (u : Floer.Polygon (Dsel.polygonData n X d₀.val) (Floer.V2.decoratedLabels G ∘ FloerGeometry.sideLabels X) ends)
  (F : GraphPolygonReferenceField d₀.val u.toFun) (i : Fin (n+1))

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "J₀" => potentialProductStructure D
local notation "Base" => blockFloerGeometry P J hJ degree
local notation "R" => FloerGeometry.polygonData (blockFloerGeometry P J hJ degree) n X d₀.val
local notation "Pair" => FloerGeometry.stripDataAtEnd (blockFloerGeometry P J hJ degree) X i
local notation "PairSel" => FloerGeometry.stripDataAtEnd Dsel X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (R) i)
local notation "eSel" => StripLikeEnd.toFun (PolygonData.endChart (Dsel.polygonData n X d₀.val) i)
local notation "L" a => Floer.V2.decoratedLabels G a
local notation "lower" => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "upper" => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
local notation "labels" => FloerGeometry.sideLabels X
local notation "out" => decide (i=0)
local notation "H" => endHalfStrip out
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "Q" => (fun w : ℂ ↦ graphPolygonResidualInput hn d₀ δ F (a) w 0)
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ (labels) (u.toFun 0) hn d₀ δ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ (labels) (u.toFun 0) hn d₀ δ P X J hJ
local notation "Jf" => graphPolygonResidualComplex G φ (labels) (u.toFun 0) hn d₀ P X J hJ
local notation "Pr" => graphPolygonResidualPrincipal G φ (labels) (u.toFun 0) hn d₀ δ P X J hJ
local notation "Fr" => graphPolygonResidualFrozen G φ (labels) (u.toFun 0) hn d₀ δ P X J hJ

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section SymbolSmooth

variable {Eg Vg Hg Mg : Type} [NormedAddCommGroup Eg] [NormedSpace ℝ Eg]
  [NormedAddCommGroup Vg] [NormedSpace ℝ Vg]
  [TopologicalSpace Hg] [TopologicalSpace Mg] [ChartedSpace Hg Mg]
  {Ig : ModelWithCorners ℝ Eg Hg} [IsManifold Ig ∞ Mg]

/-- The chart jet symbol of a smooth map with values in the chart source is smooth. -/
theorem contDiffOn_stripEndChartJetSymbol [Ig.Boundaryless] (Jg : SmoothAlmostComplexStructure Ig Mg)
    (ψg : PartialDiffeomorph Ig 𝓘(ℝ,Vg) Mg Vg ∞) {ug : Point → Mg} {U : Set Point}
    (hU : IsOpen U) (hUS : U ⊆ Floer.closedStrip) (hu : ContMDiffOn 𝓘(ℝ, Point) Ig ∞ ug U)
    (hsrc : MapsTo ug U ψg.source) :
    ContDiffOn ℝ ∞ (stripEndChartJetSymbol Jg ψg ug) U := by
  let w := ψg ∘ ug
  let A := Jg.chartPushforward ψg.toOpenPartialHomeomorph
  have hAs : ContDiffOn ℝ ∞ A ψg.target := contDiffOn_partialChartStructure Jg ψg
  have hwU : ContDiffOn ℝ ∞ w U := (ψg.contMDiffOn.comp hu hsrc).contDiffOn
  have hTarget : MapsTo w U ψg.target := fun q hq ↦ ψg.map_source (hsrc hq)
  have hP : ContDiffOn ℝ ∞ (stripEndChartPrincipal Jg ψg ug) U := hAs.comp hwU hTarget
  have hD : ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ w Floer.closedStrip q (0,1)) U := by
    have hs := hwU.fderiv_of_isOpen (m := ∞) hU (by simp)
    refine (hs.clm_apply (contDiffOn_const (c := ((0,1) : Point)))).congr ?_
    intro q hq
    change fderivWithin ℝ w Floer.closedStrip q (0,1) = fderiv ℝ w q (0,1)
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds hq) hUS)]
  have hD' : ContDiffOn ℝ ∞
      (fun q ↦ ContinuousLinearMap.apply ℝ Vg (fderivWithin ℝ w Floer.closedStrip q (0,1))) U :=
    ((ContinuousLinearMap.apply ℝ Vg : Vg →L[ℝ] (Vg →L[ℝ] Vg) →L[ℝ] Vg).contDiff
      (n := ∞)).comp_contDiffOn hD
  have hAD : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ A (w q)) U :=
    (hAs.fderiv_of_isOpen (m := ∞) ψg.open_target (by simp)).comp hwU hTarget
  have hZ : ContDiffOn ℝ ∞ (stripEndChartZerothOrder Jg ψg ug) U := by
    unfold stripEndChartZerothOrder stripChartZerothOrder
    exact hD'.clm_comp hAD
  have hform : stripEndChartJetSymbol Jg ψg ug = fun q ↦
      ((ContinuousLinearMap.fst ℝ Vg Vg).comp (ContinuousLinearMap.snd ℝ Vg (Vg × Vg))) +
        (stripEndChartPrincipal Jg ψg ug q).comp
          ((ContinuousLinearMap.snd ℝ Vg Vg).comp (ContinuousLinearMap.snd ℝ Vg (Vg × Vg))) +
        (stripEndChartZerothOrder Jg ψg ug q).comp (ContinuousLinearMap.fst ℝ Vg (Vg × Vg)) := by
    funext q
    rfl
  rw [hform]
  exact (contDiffOn_const.add (hP.clm_comp contDiffOn_const)).add (hZ.clm_comp contDiffOn_const)

theorem stripEndChartJetSymbol_ds (Jg : SmoothAlmostComplexStructure Ig Mg)
    (ψg : PartialDiffeomorph Ig 𝓘(ℝ,Vg) Mg Vg ∞) (ug : Point → Mg) (q : Point) (b : Vg) :
    stripEndChartJetSymbol Jg ψg ug q (0, b, 0) = b := by
  rw [stripEndChartJetSymbol_apply]
  simp

/-- The `∂t` coefficient of the chart jet symbol is a genuine complex structure. -/
theorem jetPrincipal_stripEndChartJetSymbol_mul_self (Jg : SmoothAlmostComplexStructure Ig Mg)
    (ψg : PartialDiffeomorph Ig 𝓘(ℝ,Vg) Mg Vg ∞) (ug : Point → Mg) {q : Point}
    (hq : ug q ∈ ψg.source) :
    jetPrincipal (stripEndChartJetSymbol Jg ψg ug q) *
      jetPrincipal (stripEndChartJetSymbol Jg ψg ug q) = -1 := by
  have hj : jetPrincipal (stripEndChartJetSymbol Jg ψg ug q) = stripEndChartPrincipal Jg ψg ug q :=
    jetPrincipal_stripCRJetCoefficient _ _
  rw [hj]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hp : ψg (ug q) ∈ ψg.target := ψg.map_source hq
  have hs : ψg.symm (ψg (ug q)) ∈ ψg.source := ψg.map_target hp
  have h := (Jg.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
    ψg.toOpenPartialHomeomorph (p := ψg (ug q)) hp (ψg.mdifferentiableAt (by simp) hs)
    (ψg.symm.mdifferentiableAt (by simp) hp) v
  rw [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] at h
  change (stripEndChartPrincipal Jg ψg ug q) ((stripEndChartPrincipal Jg ψg ug q) v) = -v
  exact h

end SymbolSmooth

/-- **Deep symbol of the original graph coefficient, exported.** -/
theorem exists_roundGraphPolygonEnd_nativeModel_decay
    (hSel : Dsel.MatchesEnds) (hPairs : Dsel.pairData = P)
    (hChart : (Dsel.polygonData n X d₀.val).endChart i = (R).endChart i)
    (hH : ∀ A B, (P A B).hamiltonian = (roundGraphHeightPairData G φ A B).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G P)
    (hGuard : ∀ w ∈ d₀.val.surface, (Q) w ∈ (Ω))
    (g : HamiltonianChord Pair (L lower) (L upper)) (hg : ends i = g.val)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞)
    (hψ : g.val chordStart ∈ ψ.source) (hzero : ψ (g.val chordStart) = 0)
    (c : StripTransverseModel Fibre)
    (hCenter : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    (hInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) :
    ∃ start ≥ (1 : ℝ), ∃ model : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ (μ),
      (stripJetOperator δ c.planes 4 model).IsInvertible ∧
      (∀ᵐ q : Point ∂(μ), start ≤ signedStripTailLength out q →
        model q = stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))) q) ∧
      (∀ ε > (0 : ℝ), ∃ L₀ : ℝ, ∀ q ∈ Floer.openStrip, L₀ < signedStripTailLength out q →
        ‖stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))) q -
          stripTailConstantSymbol (c.principal 0)‖ ≤ ε) ∧
      ContDiffOn ℝ ∞ (stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))))
        {q | q ∈ Floer.openStrip ∧ start < signedStripTailLength out q} ∧
      ∀ q ∈ Floer.openStrip, start ≤ signedStripTailLength out q →
        let C := fun z : Point ↦ chartFibreFDeriv
          (polygonEndChartTube Pair ψ (e) (F.tube G φ (labels))) z 0
        let A := stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e)))
        chordFlowRawEnd Pair (u.toFun ∘ (e)) q ∈ ψ.source ∧
        (∀ b : Fibre, A q (C q b) = C q ((Jf) ((Q) ((e) q)) b)) ∧
        ∀ v : Fibre × Fibre × Fibre,
          stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))) q
            (stripFibreJetField C q v) = A q (C q ((LC) ((Q) ((e) q)) v)) := by
  have hBase : (Base).pairData = P := blockFloerGeometry_pairData P J hJ degree
  have hB : PairSel = Pair := by
    unfold FloerGeometry.stripDataAtEnd
    rw [hPairs,hBase]
  have hP : Pair = P lower upper := by
    unfold FloerGeometry.stripDataAtEnd
    rw [hBase]
    cases i using Fin.cases <;> rfl
  let gSel := chord_castPair hB.symm g
  let gPair := chord_castPair hP g
  have hgs : gSel.val = g.val := chord_castPair_val hB.symm g
  have hgp : gPair.val = g.val := chord_castPair_val hP g
  have hLowerUpper (s : ℝ) (hs : (if i=0 then s ≤ -1 else 1 ≤ s)) :
      u.toFun ((eSel) (s,0)) ∈ (L lower) ∧ u.toFun ((eSel) (s,1)) ∈ (L upper) := by
    have hq : (s,0) ∈ H := by
      by_cases hi : i=0
      · have hs₀ : s ≤ -1 := by simpa [hi] using hs
        exact ⟨by simpa [hi] using hs₀.trans (by norm_num : (-1 : ℝ) ≤ 0),by norm_num⟩
      · have hs₀ : 1 ≤ s := by simpa [hi] using hs
        exact ⟨by simpa [hi] using (zero_le_one.trans hs₀),by norm_num⟩
    have hSides := blockFloerGeometry_chart_boundarySides P J hJ degree hn X d₀.val i hq
    have hSideLabels := harmonicEnd_sideLabels ((by decide : 1 ≤ 2).trans hn) X i
    rw [hChart,← hSideLabels.1,← hSideLabels.2]
    exact ⟨u.onSide _ hSides.1,u.onSide _ hSides.2⟩
  obtain ⟨r,hr,model,hModel,hIso,hDecay⟩ := exists_roundGraphPolygonEnd_invertibleTailModel_decay
    G φ Dsel hSel (by simpa only [hPairs] using hH) (by simpa only [hPairs] using hRound)
    X d₀.val u i lower upper (hB.trans (hP.trans (by rw [hPairs]))) gSel (hg.trans hgs.symm)
    (fun s hs ↦ (hLowerUpper s hs).1) (fun s hs ↦ (hLowerUpper s hs).2) ψ
    (hgs.symm ▸ hψ) (hgs.symm ▸ hzero) c hCenter δ hInv
  have hAs : TendstoUniformlyOn (fun s (t : ChordInterval) ↦ u.toFun ((e) (s,t))) g.val
      (endFilter out) univ := by
    simpa only [hChart,hg] using u.asymptotic i
  obtain ⟨U,hU,hGraph,hJU⟩ := hRound lower upper gPair
  have hPath (t : ChordInterval) : (t.val,g.val t) ∈ U := by
    rw [← hgp]
    simpa only [chordParameter_coe] using hGraph t.val t.property
  have hNear := eventually_endGraph_mem_of_uniformLimit (u := u.toFun ∘ (e))
    (l := endFilter out) g.val hAs hU hPath
  have hLim := chordFlowRawEnd_tendsto Pair (sphereProductForm_isSymplectic D).isNondegenerate g
    (u := u.toFun ∘ (e)) (l := endFilter out) hAs
  have hInChart := eventually_prod_principal_iff.mp (hLim.eventually (ψ.open_source.mem_nhds hψ))
  obtain ⟨l,_,hDeep⟩ := signedTailThreshold out (hNear.and hInChart)
  let start := max r (l+1)
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hPt : ∀ q ∈ Floer.openStrip, start ≤ signedStripTailLength out q →
      chordFlowRawEnd Pair (u.toFun ∘ (e)) q ∈ ψ.source ∧
      (∀ b : Fibre, stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))) q
          (chartFibreFDeriv (polygonEndChartTube Pair ψ (e) (F.tube G φ (labels))) q 0 b) =
        chartFibreFDeriv (polygonEndChartTube Pair ψ (e) (F.tube G φ (labels))) q 0
          ((Jf) ((Q) ((e) q)) b)) ∧
      ∀ v : Fibre × Fibre × Fibre,
        stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))) q
          (stripFibreJetField (fun z : Point ↦ chartFibreFDeriv
            (polygonEndChartTube Pair ψ (e) (F.tube G φ (labels))) z 0) q v) =
        stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))) q
          (chartFibreFDeriv (polygonEndChartTube Pair ψ (e) (F.tube G φ (labels))) q 0
            ((LC) ((Q) ((e) q)) v)) := by
    intro q hq hstart
    have hlen : l < signedStripTailLength out q :=
      (lt_add_one l).trans_le ((le_max_right r (l+1)).trans hstart)
    obtain ⟨hnq,hψq⟩ := hDeep q hlen
    have ht := Ioo_subset_Icc_self hq
    have hqH : q ∈ interior (H) := by
      have hs : 0 < signedEndLength i q := by
        have hp : 0 < signedStripTailLength out q := zero_lt_one.trans_le
          (hr.trans ((le_max_left r (l+1)).trans hstart))
        by_cases hi : i=0 <;> simpa [signedEndLength,signedStripTailLength,hi] using hp
      exact (mem_endInterior_iff_signedEndLength i).2 ⟨hs,hq⟩
    have hqsurf := ((R).endChart i).mapsTo_surface (interior_subset hqH)
    have hZ := graphPolygonResidualFrozen_center_zero_on_sharedEnd G φ (labels) hn d₀ δ P J hJ
      degree X Dsel hSel u F i hB.symm (fun _ _ ↦ by rw [hChart]) hqH
    have hLocal : ∀ z ∈ U, (Pair).complexStructure.tangentEndomorphism z = (J₀).toEndomorphism z.2 := by
      rw [hP]
      exact hJU
    have h := graphPolygonEndChartJetSymbol_intertwines G φ (labels) hn d₀ δ F P J hJ degree X i
      u.smooth hqH (hGuard _ hqsurf) hZ ψ (hψq q.2 ht) (roundGraphHeightAxes G φ lower upper)
      (by rw [hP]; exact roundGraphRelativePair_vectorField G φ P hH lower upper)
      hU (hnq q.2 ht) hLocal
    let C := fun z : Point ↦ chartFibreFDeriv
      (polygonEndChartTube Pair ψ (e) (F.tube G φ (labels))) z 0
    let y := chordFlowRawEnd Pair (u.toFun ∘ (e))
    let A := stripEndChartPrincipal (J₀) ψ y
    have hPure (b : Fibre) : (LC) ((Q) ((e) q)) (0,0,b) = b := by
      change (Pr) ((Q) ((e) q)) (0,0,b) + (fiberHadamardFactor (Fr) ((Q) ((e) q))) 0 = b
      have hp := graphPolygonResidualPrincipal_center_end G φ (labels) hn d₀ δ F P J hJ degree X i
        (interior_subset hqH) (0 : Fibre)
      change (Pr) ((Q) ((e) q)) = _ at hp
      rw [hp,polygonTubePrincipal_apply]
      simp
    have hConj (b : Fibre) : A q (C q b) = C q ((Jf) ((Q) ((e) q)) b) := by
      have h' := h (0,0,b)
      change stripEndChartJetSymbol (J₀) ψ y q (stripFibreJetField C q (0,0,b)) =
        C q ((Jf) ((Q) ((e) q)) ((LC) ((Q) ((e) q)) (0,0,b))) at h'
      rw [hPure,stripFibreJetField_apply] at h'
      simp only [map_zero,add_zero,stripEndChartJetSymbol_apply,zero_add] at h'
      exact h'
    refine ⟨hψq q.2 ht, hConj, fun v ↦ ?_⟩
    change stripEndChartJetSymbol (J₀) ψ y q (stripFibreJetField C q v) = A q (C q ((LC) ((Q) ((e) q)) v))
    rw [h v, hConj]
  have hSmooth : ContDiffOn ℝ ∞ (stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e))))
      {q | q ∈ Floer.openStrip ∧ start < signedStripTailLength out q} := by
    have hUo : IsOpen {q : Point | q ∈ Floer.openStrip ∧ start < signedStripTailLength out q} :=
      hOpen.inter (isOpen_lt continuous_const (contDiff_signedStripTailLength out).continuous)
    have hstart0 : 0 ≤ start := le_trans zero_le_one (hr.trans (le_max_left _ _))
    have hsubH : {q : Point | q ∈ Floer.openStrip ∧ start < signedStripTailLength out q} ⊆ H := by
      intro q hq
      have hL : 0 < signedStripTailLength out q := lt_of_le_of_lt hstart0 hq.2
      refine ⟨?_, Ioo_subset_Icc_self hq.1⟩
      by_cases hi : i = 0
      · simp only [signedStripTailLength, hi, decide_true, ite_true] at hL ⊢
        linarith
      · simp only [signedStripTailLength, hi, decide_false, Bool.false_eq_true, ite_false] at hL ⊢
        linarith
    have hflow := contMDiffOn_polygonEndFlow Dsel (sphereProductForm_isSymplectic D).isNondegenerate
      X d₀.val u i
    rw [hB, hChart] at hflow
    exact contDiffOn_stripEndChartJetSymbol (J₀) ψ hUo (fun q hq ↦ Ioo_subset_Icc_self hq.1)
      (hflow.mono hsubH) (fun q hq ↦ (hPt q hq.1 hq.2.le).1)
  have hDecay' := hDecay
  rw [hB, hChart] at hDecay'
  refine ⟨start,hr.trans (le_max_left _ _),model,hIso,?_,hDecay',hSmooth,fun q hq hstart ↦ hPt q hq hstart⟩
  filter_upwards [hModel] with q hm hstart
  have hm' := hm ((le_max_left r (l+1)).trans hstart)
  rw [hB,hChart] at hm'
  exact hm'

end JainFirst.Unconditional.Polygon.Capping
