module

public import JainFirst.Unconditional.Polygon.Index.ChartClass
public import JainFirst.Unconditional.Polygon.Index.GraphChordPrisms
public import JainFirst.Unconditional.Polygon.Index.GraphDiscWinding
public import JainFirst.Unconditional.Polygon.Index.RelativeActualParity
public import JainFirst.NativeInterface.V2.SelectedGraphUnaryRealization
import JainFirst.Unconditional.Polygon.Index.PolygonCappedIndexComparison
import JainFirst.Unconditional.Polygon.Index.SelectedStripCappedWinding
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.Unconditional.Polygon.Index.GraphChordPrisms

/-! The relative index contract on the literal selected graph geometry. -/

public noncomputable section

open CategoryTheory Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 NativeInterface NativeInterface.V2
  JainFirst.Unconditional.Final.Native
  JainFirst.Unconditional.Perturbation
  JainFirst.Unconditional.Polygon.Capping
  JainFirst.Unconditional.Polygon.Centre
  JainFirst.Unconditional.Polygon.Regular

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart E
local notation "Mₛ" => (Dt → UnitSphere)
local notation "L" => V2.decoratedLabels G
local notation "Geom" q:max => (selectedGeometry G φ q)
local notation "Branes" => (Chart.selectedBranes G φ)
local notation "δ" => (selectedWeight G φ)
local notation "Gap" q:max => (selectedActualGap G φ q)
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)

/-- The relative index with the prescribed parity on every signed class. -/
@[expose] def selectedRelativeClassIndex (q : Λ) : RelativeIndexFunction (Geom q) :=
  parityNormalizedClassIndex (Geom q) (roundGraphWinding G φ) (fun a b ↦ selectedChordIndex G φ a b q)

/-- The selected integer index reads the same ends at every seed parameter. -/
private theorem selectedRawClassIndex_seed (a q : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (x : ∀ i : Fin n, (Geom a).Generators (X i.castSucc) (X i.succ))
    (z : (Geom a).Generators (X 0) (X (Fin.last n)))
    (B : PolygonClass (TopCat.of Mₛ) L) :
    selectedRawClassIndex G φ q n X (fun i ↦ selectedGeneratorsSeedEquiv G φ a q _ _ (x i))
        (selectedGeneratorsSeedEquiv G φ a q _ _ z) B =
      selectedRawClassIndex G φ a n X x z B := by
  simp only [selectedRawClassIndex, relativeClassIndex, selectedChordIndex_seed]

variable (hc : G.Cubic)

/-- A covering family of actual stable polygon charts and the complete index
contract for its derivatives, strips, breaking and discs. -/
@[expose] def SelectedRelativeIndexAt (q : Λ) : Prop :=
  ∃ charts : PolygonChartFamily (Geom q),
    NativePolygonCharts (Geom q) Branes δ (Gap q) charts ∧
      RelativeIndexContract (Geom q) (PaperFaithful.decoratedMaslov G hc)
        Branes δ charts (selectedRelativeClassIndex G φ q)

set_option maxHeartbeats 2400000 in
/-- Every regular parameter of a good cover gives the selected graph index
contract on a covering family of actual native charts. -/
theorem selectedRelativeIndexAt_of_regularAt (cov : GoodCover G φ)
    {q : Λ} (hq : cov.RegularAt q) : SelectedRelativeIndexAt G φ hc q := by
  classical
  have hex : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
      (x : ∀ i : Fin n, (Geom q).Generators (X i.castSucc) (X i.succ))
      (z : (Geom q).Generators (X 0) (X (Fin.last n))),
      ∃ charts : Set (PolygonChart (Geom q) X x z 4),
        (∀ c ∈ charts,
          c.Realized (Geom q) X x z hn Branes δ (polygonEndGap (Geom q) (Gap q) X x z)) ∧
        (∀ c ∈ charts, ∀ b (hb : b ∈ c.region) (hz : c.sectionMap b = 0),
          ((fderiv ℝ c.sectionMap b).comp (ContinuousLinearMap.inl ℝ
            (PolygonW1p c.normData c.reference c.planes 4) (Fin (n - 2) → ℝ))).index =
            selectedRawClassIndex G φ q n X x z
              ((Geom q).configurationClass X x z (c.represent ⟨b, hb, hz⟩))) ∧
        ∀ u : (Geom q).Moduli X x z, ∃ c ∈ charts, u ∈ c.quotientChart.target := by
    intro n hn X x z
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine goodCover_charts_of_centreIndex G φ cov hq hn X x z
      (polygonEndGap (Geom q) (Gap q) X x z)
      (selectedActualGap_admissible (G := G) (φ := φ) q _ _ z).2
      (selectedRawClassIndex G φ q (m + 2) X x z) ?_
    intro c hx hz U hU
    rw [show x = fun i ↦ selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i) from funext hx,
      hz, selectedRawClassIndex_seed]
    exact centreDerivative_index_eq_selectedRawClassIndex (G := G) (φ := φ) c.2.model U hU
  choose charts hreal hpolygon hcover using hex
  have hcharts : NativePolygonCharts (Geom q) Branes δ (Gap q) charts :=
    fun n hn X x z ↦ ⟨hreal n hn X x z, hcover n hn X x z⟩
  have hpair (a b : Label) :
      PairRegularityAcceptance ((Geom q).pairData a b) hσ (Branes a) (Branes b)
        4 δ (selectedFlow G φ a b) (selectedActualGap G φ q a b) := by
    have transfer (P : Label → Label → StripData (I := sphereProductModel Dt)
        (sphereProductForm Dt)) (e : P = selectedPair G φ) :
        PairRegularityAcceptance (P a b) hσ (Branes a) (Branes b) 4 δ
          (selectedFlow G φ a b) (fun g ↦ selectedGap G φ a b (e ▸ g)) := by
      subst P
      exact selectedGap_spec G φ a b
    exact transfer (Geom q).pairData (selectedGeometry_pairData G φ q)
  have hunary : ∀ a b, UnaryStripRealization (Geom q) a b :=
    selectedGraph_unaryStripRealization G φ (selectedPair G φ)
      (potentialProductStructure Dt) (Native.Slice.Block.productStructure_compatible Dt)
      (selectedDegree G φ) (selectedSeed E) (selectedSeed_smooth E) q
  have hstrip (a b : Label) (input output : (Geom q).Generators a b) (u : Strip input output) :
      let B := stripClassWithLabels (Geom q) a b u;
      (∃ c : StripSectionChart ((Geom q).pairData a b) input output 4 δ,
        c.SectionRealized ((Geom q).pairData a b) input output (Branes a) (Branes b) ∧
        ∃ w ∈ c.core, c.map w = u.map ∧ c.sectionMap w = 0 ∧
          (fderiv ℝ c.sectionMap w).IsFredholm ∧ (fderiv ℝ c.sectionMap w).index =
            selectedRawClassIndex G φ q 1 ![a, b] (unaryInputs (Geom q) a b input) output B) ∧
      (selectedRawClassIndex G φ q 1 ![a, b] (unaryInputs (Geom q) a b input) output B : ZMod 2) =
        endDegreeParity (Geom q) ![a, b] (unaryInputs (Geom q) a b input) output := by
    obtain ⟨c, hreal, w, hw, hmap, hzero, hFredholm, hindex, hparity⟩ :=
      exists_stripSectionChart_index_eq_selectedRawClassIndex G φ a b q input output u
    refine ⟨⟨c, hreal, w, hw, hmap, hzero, hFredholm, hindex⟩, ?_⟩
    rw [← hindex]
    simp only [endDegreeParity, Fin.sum_univ_one, unaryInputs]
    exact hparity
  have hmod := relativeClassIndex_moduli_parity
    (Geom q) (roundGraphWinding G φ) (fun a b ↦ selectedChordIndex G φ a b q)
    Branes charts hcharts hpolygon hunary (fun a b input output u _ ↦ (hstrip a b input output u).2)
  have heven (a : Label) (β : DiscClass (L a)) :
      (PaperFaithful.decoratedMaslov G hc a β : ZMod 2) = 0 := by
    rw [← graphPolygonMaslov_disc G hc a β]
    exact graphPolygonMaslov_mod_two G hc _
  refine ⟨charts, hcharts, ?_⟩
  exact relativeIndexContract_of_parityNormalizedClassIndex
    (Geom q) (roundGraphWinding G φ) (fun a b ↦ selectedChordIndex G φ a b q)
    (PaperFaithful.decoratedMaslov G hc) Branes charts hpair
    (roundGraphWinding_disc_eq_decoratedMaslov G φ hc) heven hpolygon
    (fun a b input output u _ ↦ hstrip a b input output u) hmod

/-- The parameters whose selected geometries carry the relative index contract
form a residual set. -/
theorem selectedRelativeIndexAt_residual :
    {q : Λ | SelectedRelativeIndexAt G φ hc q} ∈ residual Λ := by
  obtain ⟨cov⟩ := nonempty_goodCover G φ
  filter_upwards [cov.residual_regularAt] with q hq
  exact selectedRelativeIndexAt_of_regularAt G φ hc cov hq

/-- One can choose the selected index geometry simultaneously with another
residual condition on the same perturbation parameter. -/
theorem exists_selectedRelativeIndexAt_mem
    {S : Set Λ} (hS : S ∈ residual Λ) :
    ∃ q ∈ S, SelectedRelativeIndexAt G φ hc q := by
  have h := selectedRelativeIndexAt_residual G φ hc
  obtain ⟨q, hq⟩ := (dense_of_mem_residual (inter_mem hS h)).nonempty
  exact ⟨q, hq.1, hq.2⟩

end JainFirst.Unconditional.Polygon.Index
