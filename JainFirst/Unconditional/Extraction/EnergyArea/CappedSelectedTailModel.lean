module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedEndAreaIntegral
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonCoordinates
public import JainFirst.Unconditional.Polygon.Index.GraphCappedClass
import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedDecay
import JainFirst.Unconditional.Polygon.Recover.ValueEndDecay
import JainFirst.Unconditional.Polygon.Centre.EndMaps
import JainFirst.Floer.HarmonicEndSideLabels
import JainFirst.Floer.UnaryStripSides
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Unconditional.Extraction.EnergyArea.CappedEndAreaIntegral

/-! Cut off the actual selected Hamiltonian ends while retaining the two side labels. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Floer.V4 NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice
  NativeInterface.PolygonEndLocalization Native.StripAnalysis Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Point" => (ℝ × ℝ)
local notation "P" => 𝓘(ℝ, Point)
local notation "T" => Icc (0 : ℝ) 1

/-- The selected end beyond a depth, including both boundary sides. -/
@[expose] def selectedEndTruncationDomain {n : ℕ} (i : Fin (n + 1)) (A : ℝ) : Set Point :=
  closedStrip ∩ {q | A < signedEndLength i q}

private theorem selectedEndTruncationDomain_subset_halfStrip {n : ℕ} (i : Fin (n + 1))
    {A : ℝ} (hA : 0 ≤ A) : selectedEndTruncationDomain i A ⊆ endHalfStrip (decide (i = 0)) :=
  fun _ hq ↦ (mem_endHalfStrip_iff_signedEndLength i).2 ⟨(hA.trans_lt hq.2).le, hq.1⟩

private theorem cappedEndInterior_subset_selectedEndTruncationDomain {n : ℕ} (i : Fin (n + 1)) (A : ℝ) :
    cappedEndInterior (decide (i = 0)) A ⊆ selectedEndTruncationDomain i A := by
  intro q hq
  refine ⟨Ioo_subset_Icc_self hq.2, ?_⟩
  change A < signedEndLength i q
  rw [Polygon.Centre.signedEndLength_eq_signedStripTailLength]
  exact hq.1

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "form" => sphereProductForm (Dart E)
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option Floer.V2.Label
local notation "D" => Polygon.selectedGeometry G φ
local notation "L" => V2.decoratedLabels G

variable (a : Λ) {n : ℕ} (X : Fin (n + 1) → Label) (d : PolygonDomain n)
  (x : ∀ j : Fin n, (Polygon.selectedGeometry G φ a).Generators (X j.castSucc) (X j.succ))
  (z : (Polygon.selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))

local notation "uData" => FloerGeometry.polygonData (D a) n X d
local notation "uLabels" => (L ∘ FloerGeometry.sideLabels X)
local notation "uPaths" => FloerGeometry.endPaths (D a) X x z
local notation "Lower" i:max => selectedEndSourceLabel X i
local notation "Upper" i:max => selectedEndTargetLabel X i
local notation "dim" i:max => Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration (Lower i)))
local notation "Coords" i:max => BoundaryCoordinates (dim i)
set_option quotPrecheck false in
local notation "raw" u:max i:max => (Floer.Polygon.toFun u ∘ ((uData).endChart i).toFun)

/-- A labelled cutoff homotopy on the actual selected end, with its area limit. -/
structure SelectedEndTruncation (u : Floer.Polygon (uData) (uLabels) (uPaths)) (i : Fin (n + 1)) where
  start : ℝ
  start_nonneg : 0 ≤ start
  map : ℝ → ChordInterval × Point → Mₛ
  continuousOn : ∀ R A, start ≤ A →
    ContinuousOn (map R) ((univ : Set ChordInterval) ×ˢ selectedEndTruncationDomain i A)
  smooth : ∀ R A b, start ≤ A →
    ContMDiffOn P Iₛ ∞ (fun q ↦ map R (b, q)) (selectedEndTruncationDomain i A)
  at_zero : ∀ R q, q ∈ selectedEndTruncationDomain i start →
    map R (chordStart, q) = (raw u i) q
  before : ∀ R b q, q ∈ selectedEndTruncationDomain i start → signedEndLength i q ≤ R →
    map R (b, q) = (raw u i) q
  after : ∀ R q, q ∈ selectedEndTruncationDomain i start → R + 1 ≤ signedEndLength i q →
    map R (chordFinish, q) = (uPaths) i (chordParameter q.2)
  lower : ∀ R b s, start < signedEndLength i (s, 0) → map R (b, (s, 0)) ∈ L (Lower i)
  upper : ∀ R b s, start < signedEndLength i (s, 1) → map R (b, (s, 1)) ∈ L (Upper i)
  uniform_limit : ∀ ε > (0 : ℝ), ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ T,
    ∀ b : ChordInterval, ∀ R : ℝ, dist (map R (b, (s, t))) ((uPaths) i (chordParameter t)) < ε
  integrable : ∀ A ≥ start, ∀ R b,
    IntegrableOn (planeAreaDensity (form).val (fun q ↦ map R (b, q)))
      (cappedEndInterior (decide (i = 0)) A)
  original_integrable : ∀ A ≥ start,
    IntegrableOn (planeAreaDensity (form).val (raw u i)) (cappedEndInterior (decide (i = 0)) A)
  area_limit : ∀ A ≥ start,
    Tendsto (fun R : ℝ ↦ ∫ q in cappedEndInterior (decide (i = 0)) A,
        planeAreaDensity (form).val (fun p ↦ map R (chordFinish, p)) q) atTop
      (𝓝 (∫ q in cappedEndInterior (decide (i = 0)) A, planeAreaDensity (form).val (raw u i) q))

private theorem selectedUnaryPolygonEnd_boundary (Y : Fin 2 → Label) (d₁ : PolygonDomain 1)
    (x₁ : ∀ j : Fin 1, (Polygon.selectedGeometry G φ a).Generators (Y j.castSucc) (Y j.succ))
    (z₁ : (Polygon.selectedGeometry G φ a).Generators (Y 0) (Y 1))
    (u : Floer.Polygon ((Polygon.selectedGeometry G φ a).polygonData 1 Y d₁)
      (V2.decoratedLabels G ∘ FloerGeometry.sideLabels Y) ((Polygon.selectedGeometry G φ a).endPaths Y x₁ z₁))
    (i : Fin 2) (s : ℝ) :
    u.toFun ((((Polygon.selectedGeometry G φ a).polygonData 1 Y d₁).endChart i).toFun (s, 0)) ∈
      V2.decoratedLabels G (selectedEndSourceLabel Y i) ∧
    u.toFun ((((Polygon.selectedGeometry G φ a).polygonData 1 Y d₁).endChart i).toFun (s, 1)) ∈
      V2.decoratedLabels G (selectedEndTargetLabel Y i) := by
  have hchart (q : Point) : (((Polygon.selectedGeometry G φ a).polygonData 1 Y d₁).endChart i).toFun q =
      UnaryStrip.unaryFullStripChart d₁ (q.1 + UnaryStrip.endOffset i, q.2) := by
    rw [selectedPolygonData_unary G φ a Y d₁, UnaryStrip.polygonData_endChart,
      UnaryStrip.unaryEndChart_apply, UnaryStrip.canonicalEndChart_apply]
    rfl
  have hSides := UnaryStrip.unaryFullStripChart_sides d₁ (s + UnaryStrip.endOffset i)
  rw [hchart, hchart]
  fin_cases i <;> exact ⟨u.onSide 1 hSides.1, u.onSide 0 hSides.2⟩

private theorem selectedPolygonEnd_boundary (hn : 0 < n)
    (u : Floer.Polygon (uData) (uLabels) (uPaths)) (i : Fin (n + 1)) (s : ℝ)
    (hs : 0 ≤ signedEndLength i (s, 0)) :
    (raw u i) (s, 0) ∈ L (Lower i) ∧ (raw u i) (s, 1) ∈ L (Upper i) := by
  by_cases hn₁ : n = 1
  · subst n
    exact selectedUnaryPolygonEnd_boundary G φ a X d x z u i s
  · have hn₂ : 2 ≤ n := by omega
    have hq : (s, 0) ∈ endHalfStrip (decide (i = 0)) :=
      (mem_endHalfStrip_iff_signedEndLength i).2 ⟨hs, by norm_num [closedStrip]⟩
    have hq₁ : (s, 1) ∈ closedStrip := by norm_num [closedStrip]
    have hChart₀ := Polygon.Recover.selected_endChart_eq_harmonic (G := G) (φ := φ)
      (hn := hn₂) (X := X) a d i hq.2
    have hChart₁ := Polygon.Recover.selected_endChart_eq_harmonic (G := G) (φ := φ)
      (hn := hn₂) (X := X) a d i hq₁
    have hSides :
        ((harmonicAffineEndRadii d hn₂).chart i).toFun (s, 0) ∈
            d.side (if i = 0 then finRotate (n + 1) i else i) ∧
          ((harmonicAffineEndRadii d hn₂).chart i).toFun (s, 1) ∈
            d.side (if i = 0 then i else finRotate (n + 1) i) := by
      rcases n with _ | k
      · omega
      · exact (harmonicAffineEndRadii d hn₂).chart_boundarySides i hq
    have hLabels := harmonicEnd_sideLabels (by omega : 1 ≤ n) X i
    change u.toFun (((uData).endChart i).toFun (s, 0)) ∈ L (Lower i) ∧
      u.toFun (((uData).endChart i).toFun (s, 1)) ∈ L (Upper i)
    rw [hChart₀, hChart₁, selectedEndSourceLabel, selectedEndTargetLabel, ← hLabels.1, ← hLabels.2]
    exact ⟨u.onSide _ hSides.1, u.onSide _ hSides.2⟩

private theorem nonempty_selectedEndTruncation_of_decay (hn : 0 < n)
    (u : Floer.Polygon (uData) (uLabels) (uPaths)) (i : Fin (n + 1))
    (hDecay : ∀ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Coords i) Mₛ (Coords i) ∞),
      (uPaths) i chordStart ∈ ψ.source → ψ ((uPaths) i chordStart) = 0 →
      let v := chordFlowRawEnd ((D a).stripDataAtEnd X i) (raw u i)
      ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ T,
        v (s, t) ∈ ψ.source ∧ ‖ψ (v (s, t))‖ +
          ‖fderivWithin ℝ (ψ ∘ v) closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|)) :
    Nonempty (SelectedEndTruncation G φ a X d x z u i) := by
  let B := (D a).stripDataAtEnd X i
  let B₀ := roundGraphHeightPairData G φ (Lower i) (Upper i)
  let out := decide (i = 0)
  let v := chordFlowRawEnd B (raw u i)
  obtain ⟨g, hg⟩ := Polygon.Recover.exists_endPaths_chord G φ a X x z i
  have hB : B = (D a).pairData (Lower i) (Upper i) := by
    change (D a).stripDataAtEnd X i = (D a).pairData (Lower i) (Upper i)
    unfold FloerGeometry.stripDataAtEnd selectedEndSourceLabel selectedEndTargetLabel
    cases i using Fin.cases <;> rfl
  have hH : B.hamiltonian = B₀.hamiltonian := by
    rw [hB, Polygon.selectedGeometry_pairData]
    exact Polygon.selectedPair_hamiltonian G φ (Lower i) (Upper i)
  have hflow : chordFlow B = chordFlow B₀ := by
    unfold chordFlow chordVectorField
    rw [hH]
  let g₀ : HamiltonianChord B₀ (L (Lower i)) (L (Upper i)) :=
    ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
      rw [← hH]; exact g.property.2.2.2 t ht⟩
  obtain ⟨ψ, Q, hsrc, hcentre, _, _, hL, hU, _⟩ :=
    exists_height_reference_endDarbouxChart G φ (Lower i) (Upper i) g₀
  let w := ψ ∘ v
  have hψsrc : (uPaths) i chordStart ∈ ψ.source := by rw [hg]; exact hsrc
  have hψcentre : ψ ((uPaths) i chordStart) = 0 := by rw [hg]; exact hcentre
  have hz : (0 : Coords i) ∈ ψ.target := by
    rw [← hψcentre]
    exact ψ.map_source hψsrc
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hz)
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hrρ : r < ρ := half_lt_self hρ
  let Φ (p : ℝ × Coords i) := chordFlow B 0 p.1 (ψ.symm p.2)
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × Coords i) Iₛ ∞ Φ ((univ : Set ℝ) ×ˢ ball 0 ρ) := by
    have ht : ContMDiff 𝓘(ℝ, ℝ × Coords i) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun p : ℝ × Coords i ↦ ((0 : ℝ), p.1)) :=
      contMDiff_const.prodMk contDiff_fst.contMDiff
    have hp : ContMDiffOn 𝓘(ℝ, ℝ × Coords i) Iₛ ∞
        (fun p : ℝ × Coords i ↦ ψ.symm p.2) ((univ : Set ℝ) ×ˢ ball 0 ρ) :=
      ψ.symm.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hp ↦ hball hp.2)
    exact (chordFlow_contMDiff B hσ).comp_contMDiffOn (ht.contMDiffOn.prodMk hp)
  obtain ⟨κ, hκ, C, hC, hbound⟩ := hDecay ψ hψsrc hψcentre
  have habs : Tendsto (fun s : ℝ ↦ |s|) (endFilter out) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hlim : Tendsto (fun s : ℝ ↦ C * Real.exp (-κ * |s|)) (endFilter out) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul C
  have hBound : ∀ᶠ s in endFilter out, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧ ‖w (s, t)‖ ≤ r ∧
      ‖w (s, t)‖ + ‖fderivWithin ℝ w closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
    filter_upwards [hbound, hlim.eventually (gt_mem_nhds hr)] with s hst hsmall t ht
    exact ⟨(hst t ht).1, ((le_add_of_nonneg_right (norm_nonneg _)).trans (hst t ht).2).trans hsmall.le,
      (hst t ht).2⟩
  obtain ⟨A₀, hA₀⟩ := Polygon.Recover.exists_deep_of_eventually_endFilter i hBound
  let start := max 0 A₀
  have hstart : 0 ≤ start := le_max_left _ _
  have hdeep (A : ℝ) (hA : start ≤ A) (q : Point) (hq : q ∈ selectedEndTruncationDomain i A) :
      v q ∈ ψ.source ∧ ‖w q‖ ≤ r ∧
        ‖w q‖ + ‖fderivWithin ℝ w closedStrip q‖ ≤ C * Real.exp (-κ * |q.1|) := by
    have hlen : A₀ < signedEndLength i q := (le_max_right 0 A₀).trans_lt (hA.trans_lt hq.2)
    exact hA₀ q hlen q.2 hq.1
  have hv : ContMDiffOn P Iₛ ∞ v (endHalfStrip out) :=
    contMDiffOn_polygonEndFlow (D a) hσ X d u i
  have hw (A : ℝ) (hA : start ≤ A) : ContDiffOn ℝ ∞ w (selectedEndTruncationDomain i A) :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp
      (hv.mono (selectedEndTruncationDomain_subset_halfStrip i (hstart.trans hA)))
      (fun q hq ↦ (hdeep A hA q hq).1))
  have hsmall (A : ℝ) (hA : start ≤ A) (q : Point) (hq : q ∈ selectedEndTruncationDomain i A) :
      ‖w q‖ < ρ := (hdeep A hA q hq).2.1.trans_lt hrρ
  have hrecover (A : ℝ) (hA : start ≤ A) (q : Point) (hq : q ∈ selectedEndTruncationDomain i A) :
      Φ (q.2, w q) = (raw u i) q := by
    calc
      Φ (q.2, w q) = chordFlow B 0 q.2 (v q) :=
        congrArg (chordFlow B 0 q.2) (ψ.left_inv (hdeep A hA q hq).1)
      _ = (raw u i) q := chordFlowRawEnd_recover B hσ (raw u i) q
  have hchord (t : ℝ) (ht : t ∈ T) : Φ (t, 0) = (uPaths) i (chordParameter t) := by
    have hψ₀ : ψ.symm 0 = (uPaths) i chordStart :=
      (congrArg (fun p ↦ ψ.symm p) hψcentre.symm).trans (ψ.left_inv hψsrc)
    have ht' : chordParameter t = (⟨t, ht⟩ : ChordInterval) := projIcc_of_mem _ ht
    have hval (b : ChordInterval) : (uPaths) i b = g.val b := ContinuousMap.congr_fun hg b
    calc
      Φ (t, 0) = chordFlow B 0 t (g.val chordStart) :=
        congrArg (chordFlow B 0 t) (hψ₀.trans (hval chordStart))
      _ = g.val (⟨t, ht⟩ : ChordInterval) := chord_eq_flow B hσ g (⟨t, ht⟩ : ChordInterval)
      _ = (uPaths) i (chordParameter t) := (congrArg g.val ht'.symm).trans (hval _).symm
  let f (R : ℝ) (bq : ChordInterval × Point) := cappedEndMap Φ w out R bq.1.val bq.2
  have hlimit (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in endFilter out, ∀ t ∈ T,
      ∀ b : ChordInterval, ∀ R : ℝ, dist (f R (b, (s, t))) ((uPaths) i (chordParameter t)) < ε := by
    have hw₀ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ s in endFilter out, ∀ t ∈ T, ‖w (s, t)‖ < δ := by
      filter_upwards [hbound, hlim.eventually (gt_mem_nhds hδ)] with s hs hδs t ht
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht).2).trans_lt hδs
    filter_upwards [eventually_cappedEndHomotopy_dist_lt Φ w out hρ hΦ.continuousOn hw₀ hε] with s hs t ht b R
    rw [← hchord t ht]
    exact hs t ht b.val b.property R
  have hArea (A : ℝ) (hA : start ≤ A) :
      (∀ R b, IntegrableOn (planeAreaDensity (form).val (fun q ↦ f R (b, q))) (cappedEndInterior out A)) ∧
      IntegrableOn (planeAreaDensity (form).val (raw u i)) (cappedEndInterior out A) ∧
      Tendsto (fun R : ℝ ↦ ∫ q in cappedEndInterior out A,
          planeAreaDensity (form).val (fun p ↦ f R (chordFinish, p)) q) atTop
        (𝓝 (∫ q in cappedEndInterior out A, planeAreaDensity (form).val (raw u i) q)) := by
    have hsub := cappedEndInterior_subset_selectedEndTruncationDomain i A
    obtain ⟨hc, ho, hl⟩ := cappedEndArea_converges (form) Φ w out A (hstart.trans hA)
      hrρ hC hκ hΦ ((hw A hA).mono hsub) (fun q hq ↦ (hdeep A hA q (hsub hq)).2.1)
      (fun q hq ↦ (hdeep A hA q (hsub hq)).2.2)
    have hOpen := isOpen_cappedEndInterior out A
    have hDens : EqOn (planeAreaDensity (form).val (fun q ↦ Φ (q.2, w q)))
        (planeAreaDensity (form).val (raw u i)) (cappedEndInterior out A) := by
      intro q hq
      apply planeAreaDensity_congr_nhds (form)
      filter_upwards [hOpen.mem_nhds hq] with p hp
      exact hrecover A hA p (hsub hp)
    refine ⟨fun R b ↦ hc R b.val b.property, ho.congr_fun hDens hOpen.measurableSet, ?_⟩
    rw [← setIntegral_congr_fun hOpen.measurableSet hDens]
    exact hl
  refine ⟨{
    start := start
    start_nonneg := hstart
    map := f
    continuousOn := ?_
    smooth := fun R A b hA ↦ contMDiffOn_cappedEndMap Φ w out R b.val b.property hΦ (hw A hA) (hsmall A hA)
    at_zero := ?_
    before := ?_
    after := ?_
    lower := ?_
    upper := ?_
    uniform_limit := hlimit
    integrable := fun A hA ↦ (hArea A hA).1
    original_integrable := fun A hA ↦ (hArea A hA).2.1
    area_limit := fun A hA ↦ (hArea A hA).2.2 }⟩
  · intro R A hA
    have hcont := continuousOn_cappedEndHomotopy Φ w out R hΦ.continuousOn
      (hw A hA).continuousOn (hsmall A hA)
    exact hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun bq hbq ↦ ⟨bq.1.property, hbq.2⟩)
  · intro R q hq
    exact (cappedEndMap_at_zero Φ w out R q).trans (hrecover start le_rfl q hq)
  · intro R b q hq hR
    have hh : signedStripTailLength out q ≤ R := by
      rw [← Polygon.Centre.signedEndLength_eq_signedStripTailLength]
      exact hR
    exact (cappedEndMap_before Φ w out R b.val hh).trans (hrecover start le_rfl q hq)
  · intro R q hq hR
    have hh := hR.trans_eq (Polygon.Centre.signedEndLength_eq_signedStripTailLength i q)
    exact (cappedEndMap_after Φ w out R hh).trans (hchord q.2 hq.1)
  · intro R b s hs
    have hq : (s, 0) ∈ selectedEndTruncationDomain i start := ⟨by norm_num [closedStrip], hs⟩
    have hsides := selectedPolygonEnd_boundary G φ a X d x z hn u i s (hstart.trans_lt hs).le
    have hlower : v (s, 0) ∈ L (Lower i) := by
      change chordFlow B 0 0 ((raw u i) (s, 0)) ∈ _
      rw [chordFlow_self]
      exact hsides.1
    have hmem : w (s, 0) ∈ boundaryPlane (dim i) :=
      (hL.apply_mem_iff (hdeep start le_rfl _ hq).1).2 hlower
    apply cappedEndMap_mem_label Φ w out R b.val b.property (s, 0) _ _ hmem (hsmall start le_rfl _ hq)
    intro p hp hpn
    change chordFlow B 0 0 (ψ.symm p) ∈ _
    rw [chordFlow_self]
    exact (hL.symm_apply_mem_iff (hball (mem_ball_zero_iff.mpr hpn))).2 hp
  · intro R b s hs
    have hq : (s, 1) ∈ selectedEndTruncationDomain i start := ⟨by norm_num [closedStrip], hs⟩
    have hs' : start < signedEndLength i (s, 0) := hs
    have hsides := selectedPolygonEnd_boundary G φ a X d x z hn u i s (hstart.trans_lt hs').le
    have hUpper : v (s, 1) ∈ chordFlow B₀ 0 1 ⁻¹' L (Upper i) := by
      have he : chordFlow B₀ 0 1 (v (s, 1)) = (raw u i) (s, 1) := by
        calc
          _ = chordFlow B 0 1 (v (s, 1)) := congrArg (fun F ↦ F 0 1 (v (s, 1))) hflow.symm
          _ = _ := chordFlowRawEnd_recover B hσ (raw u i) (s, 1)
      exact Set.mem_preimage.mpr (he.symm ▸ hsides.2)
    have hmem : w (s, 1) ∈ Q := (hU.apply_mem_iff (hdeep start le_rfl _ hq).1).2 hUpper
    apply cappedEndMap_mem_label Φ w out R b.val b.property (s, 1) _ _ hmem (hsmall start le_rfl _ hq)
    intro p hp hpn
    change chordFlow B 0 1 (ψ.symm p) ∈ _
    rw [hflow]
    exact (hU.symm_apply_mem_iff (hball (mem_ball_zero_iff.mpr hpn))).2 hp

/-- Every end of every actual selected positive-arity polygon admits the
labelled cutoff homotopy with the exact original area as its limit. -/
theorem nonempty_selectedEndTruncation (hn : 0 < n)
    (u : Floer.Polygon (uData) (uLabels) (uPaths)) (i : Fin (n + 1)) :
    Nonempty (SelectedEndTruncation G φ a X d x z u i) :=
  nonempty_selectedEndTruncation_of_decay G φ a X d x z hn u i
    (fun ψ hs hz ↦ exists_selectedPolygonEnd_decay G φ a X d x z hn u i ψ hs hz)

end JainFirst.Unconditional.Extraction.EnergyArea
