module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalInternalDiscReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalInternalSignedProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry

/-! The actual compact disc-to-disc junction on the original forest.
The full growing signed cut supplies both radial endpoint inequalities;
the retained actual packet supplies every occupied and vacant readout.
All direct children at the recorded parent point participate in the
nearest comparison. No new probe-to-outer-width premise is imposed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- One selected actual compact disc-to-disc packet controls every later
nearest original probe outside its full growing lower or upper cut.
The output value is the literal original parent map at its recorded
attachment, and the clock is chosen before any later probe. -/
theorem compact_original_disc_parent_signed_junction_of_actual_maximality
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner outer : Fin N) (top topOut : Bool)
    (hEdgeIn : (oldActual.shapes.shape inner).edge = some top)
    (hEdgeOut : (oldActual.shapes.shape outer).edge = some topOut)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    (qParent : ℂ) (hParent : Forest.parent inner = some (outer,qParent)) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      ∀ (ψ : ℕ → ℕ),StrictMono ψ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (rad n * |P.scale inner (sel (ψ n))|) / |P.scale outer (sel (ψ n))|)
          atTop (𝓝 0) →
        Tendsto (fun n ↦
          (probe n-P.center outer (sel (ψ n)))/(P.scale outer (sel (ψ n)):ℂ))
          atTop (𝓝 qParent) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,(stripParameter (probe n).re,chordParameter (probe n).im) ∈
          if top then nativeUpperDiscExterior (P.center inner (sel (ψ n))).re
            |P.scale inner (sel (ψ n))| (rad n)
          else nativeLowerDiscExterior (P.center inner (sel (ψ n))).re
            |P.scale inner (sel (ψ n))| (rad n)) →
        (∀ j,Forest.parent j = some (outer,qParent) → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (ψ n))) ≤ dist (probe n) (P.center j (sel (ψ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (ψ n)))).map (L (probe n)))
          atTop (𝓝 (P.map outer qParent)) := by
  have hNear : immediateNativeAncestor P inner outer :=
    hNearest.nearest inner outer qParent hParent
  obtain ⟨q,_hq,hRel,C,points,hSources,hF,κ,hκ,hOriginal,Rmark,hMarks⟩ :=
    compact_packed_signed_disc_nearest_readout_with_sources
      g Q R hMax oldActual hL hU hCut hNeg hPos inner outer top topOut hNear
      hEdgeIn hEdgeOut hData hB
  have hqEq : q = qParent :=
    tendsto_nhds_unique hRel (Forest.parent_site hParent).2.2.2.1
  subst q
  let sel := C.select ∘ κ
  have hSel : StrictMono sel := C.strict.comp hκ
  have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
    cases top
    · exact hL
    · exact hU
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro ψ hψ probe rad hRad hSlow hAt hStrip hOutside hClosest
  have hStripIm : ∀ᶠ n in atTop,(probe n).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hStrip] with n hn
    exact hn
  obtain ⟨hPositive,hLowAbs,hHighAbs⟩ :=
    ContinuationLevelClass.original_boundary_probe_endpoint_ratios_from_slow_cuts
      oldActual Forest hParent hEdgeIn (sel ∘ ψ) (hSel.comp hψ) rad hRad hSlow
      probe hAt hStripIm hOutside
  have hLow : RadialBelow (C.width 0 ∘ κ ∘ ψ)
      (fun n ↦ dist (probe n) (P.center inner (sel (ψ n)))) := by
    refine hLowAbs.congr' ?_
    filter_upwards [(hSel.comp hψ).tendsto_atTop.eventually (P.scale_nonzero inner)] with n hn
    change |P.scale inner (sel (ψ n))|/dist (probe n) (P.center inner (sel (ψ n))) =
      C.width 0 (κ (ψ n))/dist (probe n) (P.center inner (sel (ψ n)))
    rw [C.first]
    dsimp only [sel,Function.comp_apply] at hn ⊢
    simp only [actualPackedBoundaryWidth,ite_eq_right hn]
  have hHigh : RadialBelow
      (fun n ↦ dist (probe n) (P.center inner (sel (ψ n))))
      (C.width (Fin.last C.m) ∘ κ ∘ ψ) := by
    refine hHighAbs.congr' ?_
    filter_upwards [(hSel.comp hψ).tendsto_atTop.eventually (P.scale_nonzero outer)] with n hn
    change dist (probe n) (P.center inner (sel (ψ n)))/|P.scale outer (sel (ψ n))| =
      dist (probe n) (P.center inner (sel (ψ n)))/C.width (Fin.last C.m) (κ (ψ n))
    rw [C.last]
    dsimp only [sel,Function.comp_apply] at hn ⊢
    simp only [actualPackedBoundaryWidth,ite_eq_right hn]
  exact C.nearest_direct_child_probe_limit_of_endpoint_ratios
    inner outer qParent top (D' (Q.root inner)) hBrane hData Forest hNearest hParent
    (oldActual.shapes.shape inner) hEdgeIn (oldActual.shapes.anchors.anchor inner)
    points hSources hF κ hκ Rmark hMarks ψ hψ probe hStripIm hPositive hLow hHigh hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_disc_parent_signed_junction_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_disc_parent_signed_junction_of_actual_maximality
