module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalCompact
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestBandAssembly
public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsPaper
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleForestLevels

/-! The actual compact continuation forest on the selected original
strip sequence. Only the real no-neck links for the chosen nearest
bands remain input. Every point of the selected initial punctures is
represented, and no unrelated family or alternative root is chosen. -/

@[expose] public noncomputable section

open BigOperators Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option pp.sorrySource true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

variable {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}

abbrev CompactForestLevelReadback.Site {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) := CompactOrderedRootSite W.punctures

def CompactForestLevelReadback.roots {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) (j : W.Site) : NativeBubbleRootDatum Ω :=
  ⟨W.datum j.1,j.2.val,L₀,L₁,W.filled j.1 j.2.val⟩

theorem CompactForestLevelReadback.site_injective {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) :
    Injective (fun j : W.Site ↦ (j.1,j.2.val)) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have hh : i = j := congrArg Prod.fst h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (congrArg Prod.snd h))

/-- The actual initial charged charts and subsequent native anchored
maximum. Every immutable analytic curve is stored in the packing,
and every seed has its own exact embedding into the maximum. -/
structure CompactForestPacking {Pminus Pplus : StripData Ω}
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
  anchor : FrozenPayloadPackingNativeAnchors (fun j : W.Site ↦ j.1)
    (fun i ↦ W.ordered.centre i ∘ τ) retains
  maximal : FrozenPayloadAnchoredPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull seedPayload)
    gap (fun j : W.Site ↦ j.1) (fun i ↦ W.ordered.centre i ∘ τ) size

/-- Choose the anchored maximum from the genuine sites of the same
window packet, with the finite-family uniform native area gap. -/
theorem exists_compact_forest_packing {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (hD : D = F.family.data b) (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B) :
    Nonempty (CompactForestPacking W) := by
  classical
  subst D
  have hData (i : Fin (W.length+1)) (p : R2) (_ : p ∈ W.punctures i) :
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
  obtain ⟨τ,hτ,_,C,g,P,e,Q,hQ,hP,hPC,hPR,hPS⟩ :=
    compact_physical_payload_packing_on_ordered_levels F b u hL hU W.ordered W.threshold W.punctures
      W.limit W.native_windows W.datum hData hB
  have hRoot (i) : Q.root i = e i := congrFun hQ i
  obtain ⟨N,P',Q',R',_,hA,hMax⟩ := exists_maximal_anchored_payload_packing_of_literal_roots Q g
    (fun j : W.Site ↦ j.1) (fun i ↦ W.ordered.centre i ∘ τ)
    (fun k ↦ (C (e k)).edge) (fun k ↦ (C (e k)).center) (fun k ↦ (C (e k)).radius)
    (fun k ↦ (C (e k)).radius_pos) (fun k ↦ (C (e k)).radius_tendsto)
    (fun k ↦ by rw [hRoot]; exact (C (e k)).center_tendsto)
    (fun k ↦ by rw [hRoot]; exact (C (e k)).correct_edge)
    (fun k n ↦ by rw [hRoot]; exact hPC k n) hPR (fun k ↦ (hPS k).1)
    ((u 0).energy_nonneg.trans (hB 0)) (Eventually.of_forall hB)
  exact ⟨⟨τ,hτ,g,P,C,e,Q,hQ,hP,hPC,hPR,hPS,N,P',Q',R',hA,hMax⟩⟩

/-- The selected level windows, literal concentration sets and all raw
chart jets survive on the actual maximum's original subsequence. -/
theorem CompactForestPacking.native_windows {Pminus Pplus : StripData Ω}
    {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}
    (A : CompactForestPacking W) (i : Fin (W.length+1)) :
    NativeSelectedBubbleWindows u A.packing.subsequence
      (W.ordered.centre i ∘ A.τ ∘ A.retains.select)
      (W.threshold i) univ (W.punctures i) (W.limit i) := by
  have hσ := A.retains.original_subsequence.trans
    (congrArg (fun s ↦ s ∘ A.retains.select) A.seedSequence)
  rw [hσ]
  exact ((W.native_windows i).refine A.strict).refine A.retains.select_strict

/-- These are the outstanding actual no-neck comparisons. An equality
already read from the raw curves can be used directly; otherwise the
finite bands consist of real original physical samples on a further
strict selection of the same sequence. -/
def CompactForestLink (σ : ℕ → ℕ) (x y : X) : Prop :=
  x = y ∨ ∃ κ : ℕ → ℕ, StrictMono κ ∧ Nonempty (PhysicalNeckBandChain u (σ ∘ κ) x y)

/-- Only nearest geometric edges and outer connections to the original
filled level need a link. No equality is demanded for a non-nearest
pair of charts. -/
structure CompactForestBands {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) (A : CompactForestPacking W) : Prop where
  root : ∀ i, (¬ ∃ j, NativeAffineParent A.packing.center A.packing.scale A.packing.attachment i j) →
    CompactForestLink (u := u) A.packing.subsequence
      (A.payload.terminal i).payload.attachmentValue (W.roots (A.payload.root i)).filledValue
  nearest : ∀ i j z, immediateNativeAncestor A.packing i j → z ∈ A.packing.attachment j →
    Tendsto (fun n ↦ (A.packing.center i n - A.packing.center j n) /
      (A.packing.scale j n : ℂ)) atTop (𝓝 z) →
    CompactForestLink (u := u) A.packing.subsequence
      (A.payload.terminal i).payload.attachmentValue (A.packing.map j z)

/-- The forest remains on the chosen maximum, with every represented
site covered by an actual component ending at the matched level. -/
theorem exists_compact_matched_forest {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) (A : CompactForestPacking W) (h : CompactForestBands W A) :
    ∃ T : MatchedNativeBubbleForest A.packing W.roots,
      T.root = A.payload.root ∧ HEq T.bubble (fun i ↦ (A.payload.terminal i).payload) ∧
      A.packing.subsequence = W.ordered.subsequence ∘ A.τ ∘ A.retains.select ∧
      (∀ j : W.Site, ∃ i, T.parent i = none ∧ T.root i = j) := by
  have hOrd (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n) - W.ordered.centre i (A.τ n)) atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  have hEq {σ : ℕ → ℕ} {x y : X} (hb : CompactForestLink (u := u) σ x y) : x = y := by
    rcases hb with e|⟨_,_,⟨C⟩⟩
    · exact e
    · exact C.mark_eq
  obtain ⟨T,hRt,hT⟩ := exists_matched_forest_of_anchored_native_marks A.payload A.retains
    A.anchor hOrd W.site_injective (fun i ↦ W.filled i.1 i.2.val)
    (fun i hi ↦ hEq (h.root i hi)) (fun i j z hij hz hlim ↦ hEq (h.nearest i j z hij hz hlim))
  refine ⟨T,hRt,hT,A.retains.original_subsequence.trans (congrArg (fun s ↦ s ∘ A.retains.select)
    A.seedSequence),?_⟩
  intro j
  let i := A.seedSites.symm j
  have hR : T.root (A.retains.indices i) = j := by
    rw [hRt,A.retains.original_root]
    exact (congrFun A.seedRoot i).trans (A.seedSites.apply_symm_apply j)
  obtain ⟨k,hk,hkR,_⟩ := T.reaches_original_root (A.retains.indices i)
  exact ⟨k,hk,hkR.trans hR⟩

/-- Required original fixed compact pair. The whole selected geometric
packing is obtained without band premises. The last implication
states precisely the missing matching problem for that packing. -/
def CompactMatchedForestFor {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters)
    (L₀ L₁ : Set X) : Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
      ∃ W : CompactForestLevelReadback Pneg Ppos u δc δe B χ,
        ∃ A : CompactForestPacking W, CompactForestBands W A →
          ∃ T : MatchedNativeBubbleForest A.packing W.roots,
            T.root = A.payload.root ∧ HEq T.bubble (fun i ↦ (A.payload.terminal i).payload) ∧
            A.packing.subsequence = W.ordered.subsequence ∘ A.τ ∘ A.retains.select ∧
            (∀ j : W.Site, ∃ i, T.parent i = none ∧ T.root i = j)

theorem compact_matched_forest_for
    {Pneg Ppos : StripData Ω} {F : CompactContinuationFamily (E := E) Pneg Ppos}
    {b : HilbertParameters} (h : CompactSelectedBubbleWindowsFor F b L₀ L₁) :
    CompactMatchedForestFor F b L₀ L₁ := by
  obtain ⟨hL,hU,δc,hδc,δe,hδe,χ,hχ,hSeq⟩ := h
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro _ _ u B hB
  obtain ⟨W⟩ := exists_compact_forest_level_readback (hSeq u hB)
  obtain ⟨A⟩ := exists_compact_forest_packing W F b rfl hL hU hB
  exact ⟨W,A,exists_compact_matched_forest W A⟩

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  ContinuationCentralEquationPassage JainFirst.Unconditional.ContinuationRemovable

section Paper

variable {V : Type} [Fintype V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- The exact compact paper comparison, conditional only on its actual forest links. -/
theorem ordinary_stage_compact_matched_forest
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {H₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {H₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ H₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ H₁ aL₁)
    (s : Finset E) (F : CompactContinuationFamily (P₀.data s) (P₁.data s)) (b : HilbertParameters) :
    CompactMatchedForestFor F b G.vertexConstraint (edgeStage s) :=
  compact_matched_forest_for (ordinary_stage_compact_bubble_windows G φ P₀ P₁ s F b)

/-- The exact compact paper comparison, conditional only on its actual forest links. -/
theorem ordinary_stage_compact_final_matched_forest
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (P₀.data s) hΩ)
      (chordFinalFrameData (P₁.data s) hΩ)) (b : HilbertParameters) :
    CompactMatchedForestFor F b (chordFinalLower (P₀.data s) G.vertexConstraint) (edgeStage s) :=
  compact_matched_forest_for (ordinary_stage_compact_final_bubble_windows G φ P₀ P₁ s F b)

variable (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}

local notation "Uend" i:max => nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
local notation "Moved" => originalMovedLower G hRef upper hUpper a

/-- The exact compact paper comparison, conditional only on its actual forest links. -/
theorem retained_compact_image_physical_matched_forest
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (Q.data p₀ i) (Q.data p₁ i)) (b : HilbertParameters) :
    CompactMatchedForestFor F b G.vertexConstraint (Uend i).support :=
  compact_matched_forest_for (retained_compact_image_physical_bubble_windows G φ edge hR hQ p₀ p₁ i F b)

/-- The exact compact paper comparison, conditional only on its actual forest links. -/
theorem retained_compact_image_final_matched_forest
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ i) hΩ)
      (chordFinalFrameData (Q.data p₁ i) hΩ)) (b : HilbertParameters) :
    CompactMatchedForestFor F b Moved (Uend i).support :=
  compact_matched_forest_for (retained_compact_image_final_bubble_windows G φ edge hR hQ p₀ p₁ i F b)

/-- The exact compact paper comparison, conditional only on its actual forest links. -/
theorem ordinary_retained_false_physical_matched_forest
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (F : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s)) (b : HilbertParameters) :
    CompactMatchedForestFor F b G.vertexConstraint (edgeStage s) :=
  compact_matched_forest_for (ordinary_retained_false_physical_bubble_windows G φ edge hR P hQ s p forward F b)

/-- The exact compact paper comparison, conditional only on its actual forest links. -/
theorem ordinary_retained_false_final_matched_forest
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (hMoved : chordFinalLower (P.data s) G.vertexConstraint = Moved)
    (F : CompactContinuationFamily
      (if forward then chordFinalFrameData (P.data s) hΩ
        else chordFinalFrameData (Q.data p (s,false)) hΩ)
      (if forward then chordFinalFrameData (Q.data p (s,false)) hΩ
        else chordFinalFrameData (P.data s) hΩ)) (b : HilbertParameters) :
    CompactMatchedForestFor F b Moved (edgeStage s) :=
  compact_matched_forest_for (ordinary_retained_false_final_bubble_windows G φ edge hR P hQ s p forward hMoved F b)

end Paper

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_forest_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_forest_packing

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_matched_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_matched_forest

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_matched_forest_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_matched_forest_for

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_matched_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_matched_forest

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_matched_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_matched_forest

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_matched_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_matched_forest

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_matched_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_matched_forest

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_matched_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_matched_forest

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_matched_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_matched_forest

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactForestPacking.native_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestPacking.native_windows
