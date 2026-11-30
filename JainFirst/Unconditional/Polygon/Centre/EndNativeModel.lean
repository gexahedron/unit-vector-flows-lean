module

public import JainFirst.NativeInterface.V2.GraphPolygonEndJetIntertwining
public import JainFirst.NativeInterface.V2.GraphPolygonFrozenEndZero
public import JainFirst.NativeInterface.PolygonEndSobolevRestriction
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonInvertibleEndModel
public import JainFirst.Floer.HarmonicEndSideLabels
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonPreferredEndC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! The fixed original graph coefficient and the invertible model at the
same weight are related on one actual signed polygon end.

Corrected copy (gate2-centre) of `V2.exists_roundGraphPolygonEnd_nativeModel`
(`NativeInterface/V2/GraphPolygonEndNativeModel.lean`), which no longer compiles: elaborating the
separately stated height vector field identity `hV` against the `hHeight` argument of
`graphPolygonEndChartJetSymbol_intertwines` exceeds 5.6M heartbeats (whnf). Here that argument is
elaborated against its expected type. The statement is unchanged. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.NativeInterface JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.NativeInterface.PolygonEndLocalization
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripFibreJetField stripFibreJetField_apply)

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

/-- The original graph coefficient is conjugate on a deep collar to an
invertible full-strip model with the original weight, the actual chord, and
its specified adapted chart. -/
theorem exists_roundGraphPolygonEnd_nativeModel'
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
      ∀ᵐ q : Point ∂(μ), start ≤ signedStripTailLength out q →
        let C := fun z : Point ↦ chartFibreFDeriv
          (polygonEndChartTube Pair ψ (e) (F.tube G φ (labels))) z 0
        let A := stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd Pair (u.toFun ∘ (e)))
        (∀ b : Fibre, A q (C q b) = C q ((Jf) ((Q) ((e) q)) b)) ∧
        ∀ v : Fibre × Fibre × Fibre,
          model q (stripFibreJetField C q v) = A q (C q ((LC) ((Q) ((e) q)) v)) := by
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
  obtain ⟨r,hr,model,hModel,hIso⟩ := exists_roundGraphPolygonEnd_invertibleTailModel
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
  refine ⟨start,hr.trans (le_max_left _ _),model,hIso,?_⟩
  filter_upwards [hModel,ae_restrict_mem hOpen.measurableSet] with q hm hq
  intro hstart
  dsimp only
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
  have hm' := hm ((le_max_left r (l+1)).trans hstart)
  rw [hB,hChart] at hm'
  refine ⟨hConj,fun v ↦ ?_⟩
  change model q (stripFibreJetField C q v) = A q (C q ((LC) ((Q) ((e) q)) v))
  rw [hm',hConj]
  exact h v

end JainFirst.Unconditional.Polygon.Centre
