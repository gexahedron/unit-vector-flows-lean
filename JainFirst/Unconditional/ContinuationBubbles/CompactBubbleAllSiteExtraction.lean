module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleForest
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalCompactOrdered
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOriginalExtraction

/-! All-site original compact bubble extraction. Every represented site is from the
same ordered compact comparison packet; maximality and matching retain the literal
original physical rescalings, including all canonical chart derivatives. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option pp.sorrySource true
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}

/-- The chosen actual ordered compact maximum. The original seed
chart at each selected level/site is retained literally in this
maximum, not as a second extraction with the same labels. -/
structure CompactActualForestPacking {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) where
  τ : ℕ → ℕ
  strict : StrictMono τ
  gap : FrozenPayloadRootGap (fun j : W.Site ↦ W.datum j.1) (fun j ↦ j.2.val)
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X))
  seed : PhysicalAffinePacking u gap.η (Fintype.card W.Site)
  seedCharts : ∀ j : W.Site, CompactChargedPhysicalRootChart u
    (W.ordered.subsequence ∘ τ) (W.ordered.centre j.1 ∘ τ) j.2.val
  seedSites : Fin (Fintype.card W.Site) ≃ W.Site
  seedPayload : FrozenPayloadPackingOn (fun j : W.Site ↦ W.datum j.1) (fun j ↦ j.2.val)
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) seed
  seedRoot : seedPayload.root = seedSites
  seedSequence : seed.subsequence = W.ordered.subsequence ∘ τ
  seedCentre : ∀ i n, seed.center i n = compactRootPhysicalCenter (seedCharts (seedSites i)).edge
    (W.ordered.centre (seedSites i).1 (τ n)) ((seedCharts (seedSites i)).center n)
  seedScale : ∀ i n, seed.scale i n =
    compactRootSignedScale (seedCharts (seedSites i)).edge ((seedCharts (seedSites i)).radius n)
  seedMap : ∀ i, seed.domain i = compactRootDomain (seedCharts (seedSites i)).edge ∧
    seed.attachment i = ∅ ∧ seed.map i = (seedCharts (seedSites i)).physicalMap
  size : ℕ
  packing : PhysicalAffinePacking u gap.η size
  payload : FrozenPayloadPackingTrimmed (fun j : W.Site ↦ W.datum j.1) (fun j ↦ j.2.val)
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) packing
  retains : FrozenPayloadTrimmedPackingRetains (FrozenPayloadPackingTrimmed.ofFull seedPayload) payload
  actual : FrozenPayloadPackingActualMaps (fun j : W.Site ↦ j.1)
    (fun i ↦ W.ordered.centre i ∘ τ) retains
  maximal : FrozenPayloadActualMapPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull seedPayload)
    gap (fun j : W.Site ↦ j.1) (fun i ↦ W.ordered.centre i ∘ τ) size

/-- The selected datum near each literal root is the original central
datum or the actual stated signed autonomous end. -/
theorem compact_all_site_local_datum {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (i : Fin (W.length+1)) (p : R2) :
    CompactBubbleLocalDatum u W.ordered.subsequence (W.ordered.centre i) (W.datum i) p := by
  by_cases hi : i = W.ordered.zeroIndex
  · subst i
    have h0 : W.ordered.centre W.ordered.zeroIndex = fun _ ↦ 0 := funext W.ordered.literal_zero
    simp only [CompactForestLevelReadback.datum,h0,↓reduceDIte]
    exact compact_bubble_zero_shift_local u W.ordered.subsequence p
  · have h := compact_bubble_signed_local F b u W.ordered.subsequence (W.ordered.centre i)
      (W.sign ⟨i,hi⟩) (W.endPackets ⟨i,hi⟩).1.escape p
    rw [show W.datum i = _ from dite_eq_right hi]
    exact h

theorem exists_compact_actual_forest_packing {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B) :
    Nonempty (CompactActualForestPacking W) := by
  obtain ⟨τ,hτ,_,C,g,P,e,Q,hQ,hP,hPC,hPR,hPS,N,P',Q',R',_,⟨hActual⟩,hMax⟩ :=
    compact_physical_actual_map_packing_on_ordered_levels F b u hL hU W.ordered W.threshold W.punctures
      W.limit W.native_windows W.datum (fun i p _ ↦ compact_all_site_local_datum F b u W i p) hB
  exact ⟨⟨τ,hτ,g,P,C,e,Q,hQ,hP,hPC,hPR,hPS,N,P',Q',R',hActual,hMax⟩⟩

namespace CompactActualForestPacking

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}
  (A : CompactActualForestPacking W)

theorem sequence_exact :
    A.packing.subsequence = W.ordered.subsequence ∘ A.τ ∘ A.retains.select := by
  exact A.retains.original_subsequence.trans
    ((congrArg (fun s ↦ s ∘ A.retains.select) A.seedSequence).trans (Function.comp_assoc _ _ _))

theorem native_windows (i : Fin (W.length+1)) :
    NativeSelectedBubbleWindows u A.packing.subsequence
      (W.ordered.centre i ∘ A.τ ∘ A.retains.select)
      (W.threshold i) univ (W.punctures i) (W.limit i) := by
  rw [A.sequence_exact,← Function.comp_assoc,← Function.comp_assoc]
  exact ((W.native_windows i).refine A.strict).refine A.retains.select_strict

/-- The actual per-chart datum, after the two literal refinements. -/
theorem local_datum (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (hD : D = F.family.data b) (i : Fin (W.length+1)) (p : R2) :
    CompactBubbleLocalDatum u A.packing.subsequence
      (W.ordered.centre i ∘ A.τ ∘ A.retains.select) (W.datum i) p := by
  subst D
  rw [A.sequence_exact,← Function.comp_assoc,← Function.comp_assoc]
  exact A.retains.select_strict.tendsto_atTop.eventually
    (A.strict.tendsto_atTop.eventually (compact_all_site_local_datum F b u W i p))

end CompactActualForestPacking

/-- All literal native rescalings and attached sections of the original
filled levels, with one tree at every selected concentration site. -/
structure CompactOriginalAllSiteExtraction {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) where
  chosen : CompactActualForestPacking W
  trees : OriginalRescaledMatchedBubbleTrees chosen.packing W.roots
  root_exact : trees.forest.root = chosen.payload.root
  payload_exact : HEq trees.forest.bubble (fun i ↦ (chosen.payload.terminal i).payload)
  original_indices : chosen.packing.subsequence =
    W.ordered.subsequence ∘ chosen.τ ∘ chosen.retains.select

/-- Assemble the exact result from the two fixed-point comparisons on
the actual maximum. Comparisons may be verified on further original
strict selections, but no replacement chart is selected here. -/
theorem exists_compact_original_all_site_extraction {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) (A : CompactActualForestPacking W)
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent A.packing.center A.packing.scale A.packing.attachment i j) →
      (A.payload.terminal i).payload.attachmentValue = (W.roots (A.payload.root i)).filledValue)
    (hEdge : ∀ i j z, immediateNativeAncestor A.packing i j → z ∈ A.packing.attachment j →
      Tendsto (fun n ↦ (A.packing.center i n-A.packing.center j n) /
        (A.packing.scale j n : ℂ)) atTop (𝓝 z) →
      (A.payload.terminal i).payload.attachmentValue = A.packing.map j z) :
    ∃ B : CompactOriginalAllSiteExtraction W, B.chosen = A := by
  have hOrder (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n)-W.ordered.centre i (A.τ n)) atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  obtain ⟨F,hF,hPayload⟩ :=
    exists_matched_forest_of_anchored_native_marks A.payload A.retains A.actual.shapes.anchors
      hOrder W.site_injective (fun i ↦ W.filled i.1 i.2.val) hRoot hEdge
  have hSeed : Surjective (FrozenPayloadPackingTrimmed.ofFull A.seedPayload).root := by
    change Surjective A.seedPayload.root
    rw [A.seedRoot]
    exact A.seedSites.surjective
  obtain ⟨T,hT,_⟩ := exists_original_rescaled_matched_bubble_trees A.payload A.retains
    A.actual hSeed (fun i ↦ W.filled i.1 i.2.val) (F := F) hF
  exact ⟨⟨A,T,by rw [hT,hF],by rw [hT]; exact hPayload,A.sequence_exact⟩,rfl⟩

/-- The exact paper fixed-pair target, with no supplied matching claim
or chosen original charts. All level/site data are on the same
original strict selection returned by the extraction. -/
def CompactOriginalAllSiteExtractionFor {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (L₀ L₁ : Set X) : Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {i : HamiltonianChord Pplus L₀ L₁} {o : HamiltonianChord Pminus L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
      ∃ W : CompactForestLevelReadback Pminus Pplus u δc δe B χ,
        Nonempty (CompactOriginalAllSiteExtraction W)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_all_site_local_datum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_all_site_local_datum

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_actual_forest_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_actual_forest_packing

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.native_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.native_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.local_datum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.local_datum

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_original_all_site_extraction
