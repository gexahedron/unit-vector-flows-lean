module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionPhysicalCore
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFixedDisc
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionCases

/-! Actual identity-gauge graph inputs and terminal disc closure for the
compact comparison. The full real-product source window is proved from
the original central equation or its exact signed end; it is not inferred
by enlarging the complex unit ball in CompactBubbleLocalDatum. All
selected clocks and original fixed boundary labels are retained. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "IdGraph" => Diffeomorph.refl IG (R2 × X) ∞

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- Identity gauge retains the genuine local equation and density on
the prescribed full real-product source window. -/
private theorem compact_identity_graph_input_from_real_window
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (Dloc : ContinuationData Ω) (q : R2)
    (hNative : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ L ⁻¹' closedBall q 1,
      LocalContinuationEquation Dloc (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity Dloc (selectedBubbleWindowMap u σ a n) (L z)) :
    SelectedBubbleGraphInput (hΩ).isNondegenerate Dloc IdGraph
      u σ a (closedBall q 1) univ := by
  exact selected_bubble_graph_input (hΩ).isNondegenerate Dloc IdGraph
    u σ a (isCompact_closedBall q 1) (isCompact_univ : IsCompact (univ : Set X))
    (fun _ ↦ mapsTo_univ _ _) hNative
    (by simpa only [SmoothAlmostComplexStructure.pullback_refl] using
      physicalGraph_horizontal (hΩ).isNondegenerate Dloc)
    (by simpa only [SmoothAlmostComplexStructure.pullback_refl] using
      physicalGraph_vertical_tame (hΩ).isNondegenerate Dloc)

/-- The central original equation supplies every prescribed compact
unit source window, on any supplied original subsequence. -/
theorem compact_central_identity_graph_input
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (q : R2) :
    SelectedBubbleGraphInput (hΩ).isNondegenerate D IdGraph
      u σ (fun _ ↦ 0) (closedBall q 1) univ := by
  apply compact_identity_graph_input_from_real_window
  exact Eventually.of_forall fun n _ hz ↦
    selected_bubble_central_native_data u σ n hz.1

/-- A genuinely escaping original level has its exact signed
autonomous equation on the full real-product unit window. The bound is
proved for that window directly, without changing the original clock. -/
theorem compact_signed_identity_graph_input
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (positive : Bool)
    (ha : Tendsto a atTop (if positive then atTop else atBot)) (q : R2) :
    SelectedBubbleGraphInput (hΩ).isNondegenerate
      (ContinuationData.ofStripData (if positive then Ppos else Pneg)) IdGraph
      u σ a (closedBall q 1) univ := by
  apply compact_identity_graph_input_from_real_window
  have hmag (z : ℂ) (hz : L z ∈ closedBall q 1) : |z.re-q.1| ≤ 1 := by
    have h : max (dist z.re q.1) (dist z.im q.2) ≤ 1 := mem_closedBall.1 hz
    have hRe : dist z.re q.1 ≤ 1 := (le_max_left _ _).trans h
    simpa only [Real.dist_eq] using hRe
  cases positive with
  | false =>
    change Tendsto a atTop atBot at ha
    filter_upwards [ha.eventually (eventually_le_atBot (-1-q.1))] with n hn z hz
    exact selected_bubble_native_data_at_exact_end u σ a n
      (F.family.exact_negative b) hz.1
      (show z.re+a n ≤ 0 from by linarith [(abs_le.mp (hmag z hz.2)).2])
  | true =>
    change Tendsto a atTop atTop at ha
    filter_upwards [ha.eventually (eventually_ge_atTop (2-q.1))] with n hn z hz
    exact selected_bubble_native_data_at_exact_end u σ a n
      (F.family.exact_positive b) hz.1
      (show 1 ≤ z.re+a n from by linarith [(abs_le.mp (hmag z hz.2)).1])

/-- The same chosen compact level packet supplies the graph input at
every original level and site, including its literal central index. -/
theorem compact_all_site_identity_graph_input
    {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {δc δe B χ : ℝ}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (i : Fin (W.length+1)) (q : R2) :
    SelectedBubbleGraphInput (hΩ).isNondegenerate (W.datum i) IdGraph
      u W.ordered.subsequence (W.ordered.centre i) (closedBall q 1) univ := by
  by_cases hi : i = W.ordered.zeroIndex
  · subst i
    have h0 : W.ordered.centre W.ordered.zeroIndex = fun _ ↦ 0 :=
      funext W.ordered.literal_zero
    simp only [CompactForestLevelReadback.datum,h0,↓reduceDIte]
    exact compact_central_identity_graph_input u W.ordered.subsequence q
  · have h := compact_signed_identity_graph_input F b u W.ordered.subsequence
      (W.ordered.centre i) (W.sign ⟨i,hi⟩) (W.endPackets ⟨i,hi⟩).1.escape q
    rw [show W.datum i = _ from dite_eq_right hi]
    exact h

/-- Retain the same actual compact maximum and both of its literal
original refinements when producing the local graph input. -/
theorem CompactActualForestPacking.identity_graph_input
    {Pminus Pplus : StripData Ω}
    {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δc δe B χ : ℝ}
    {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}
    (A : CompactActualForestPacking W)
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (hD : D = F.family.data b) (i : Fin (W.length+1)) (q : R2) :
    SelectedBubbleGraphInput (hΩ).isNondegenerate (W.datum i) IdGraph
      u A.packing.subsequence (W.ordered.centre i ∘ A.τ ∘ A.retains.select)
      (closedBall q 1) univ := by
  subst D
  rw [A.sequence_exact,← Function.comp_assoc,← Function.comp_assoc]
  exact ((compact_all_site_identity_graph_input F b u W i q).refineOriginalForPackedPlane
    A.strict).refineOriginalForPackedPlane A.retains.select_strict

/-- The actual compact Lagrangian boundary gives terminal disc closure
in identity gauge. It retains the physical half-plane map, area, infinity
mark and compact confinement, with exactly the original frozen label. -/
theorem compact_identity_selected_disc_closure
    (Dloc : ContinuationData Ω) {K : Set X} (hK : IsCompact K)
    {q : R2} (top : Bool) {B : Set X} (hBrane : CompactRemovalBraneAt B) :
    SelectedDiscClosure (hΩ).isNondegenerate Dloc IdGraph q K top B B := by
  classical
  obtain ⟨Br,hM,hBoundary,hCompact,hLag,hRange⟩ := hBrane
  let _ := hM
  let _ := hBoundary
  let _ := hCompact
  have hClosed : IsClosed (range Br.embedding) :=
    (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
  intro Γ _hq hΓ hSource hCR hTrace hConf hArea hNC
  have hSource' : ∀ z ∈ boundaryHalfPlane, (Γ z).1 = q := hSource
  have hCR' : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin IC IG Γ boundaryHalfPlane z Complex.I =
        continuationPhysicalGraphACS (hΩ).isNondegenerate Dloc (Γ z)
          (mfderivWithin IC IG Γ boundaryHalfPlane z (1 : ℂ)) := by
    simpa only [SmoothAlmostComplexStructure.pullback_refl] using hCR
  have hTrace' (z : ℂ) (hz : z.im = 0) :
      Γ z ∈ range (Prod.map (graphBoundaryLine q.2) Br.embedding) := by
    rw [graphProductLabel_range]
    change Γ z ∈ {q' : R2 | q'.2 = q.2} ×ˢ Br.support
    rw [hRange]
    have hzHP : z ∈ boundaryHalfPlane := by
      change 0 ≤ z.im
      rw [hz]
    exact ⟨congrArg Prod.snd (hSource' z hzHP),hTrace z hz⟩
  exact fixed_boundary_disc_of_physical_graph (hΩ).isNondegenerate (hΩ).isClosed Dloc
    compact_bubble_native_embedding hLag hClosed hRange.symm hK hΓ hSource' hCR'
    hTrace' hConf hArea hNC

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_central_identity_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_central_identity_graph_input

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_signed_identity_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_signed_identity_graph_input

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_all_site_identity_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_all_site_identity_graph_input

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.identity_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.identity_graph_input

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_identity_selected_disc_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_identity_selected_disc_closure
