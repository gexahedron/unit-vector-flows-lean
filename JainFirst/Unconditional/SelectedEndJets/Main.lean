module

public import JainFirst.Unconditional.SelectedEndJets.Interfaces
public import JainFirst.Unconditional.SelectedWeight.ConsumerFit
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationAmbientJets
public import JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Selected chord-end jets: proofs

For a member `P`, a retained weight `δ` (`StageWeight G φ P δ`), a height stage `s` and a chord pair
`(i, o)` of `P.data s`:

1. `stageWeight_endDecay` (node `mixed-regularity--selected-weight`) gives one rate `rate > δ` and
   one centred chart at each end, chosen before the strip, with C¹ decay at `rate` of every strip
   from `i` to `o`, straightened by the actual flow.
2. On the tail the straightened strip solves the autonomous round equation
   (`mixedStageCompatibleCore_round_tail_cr`, from the fields `height` and `ends_round` of the
   member), its sides lie on the actual vertex brane and the actual backward-moved stage brane, which
   are Lagrangian embeddings (`mixedStageCompatibleCore_nondegenerate` with the field
   `axes_generic`), and it converges to the start point of the end chord. So
   `exists_autonomous_tail_allOrders_exp` (node `decay`) gives every order at the same rate in the
   same chart (`strip_tail_allOrders`).
3. `exists_ambientChordJets_of_chordFlow_coordinates` and
   `exponentialChordAsymptotics_of_chordFlow_coordinates` (node `decay`) turn these moving-frame jets
   into the ambient jets and the native predicate toward the original parametrized end chords, at the
   same rate.

At the full stage with disjoint final supports there are no chords (`StageWeight`, third part).
Nothing is assumed about the strips beyond what `Strip` carries, and nothing about the interior
structure of the member.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.SelectedEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Wb" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "ι" => sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- An eventual statement on a strip tail holds on a closed ray `x ≥ R` (input) or `x ≤ -R`
(output) with `R ≥ 0`. -/
theorem exists_ray_of_eventually (out : Bool) {p : ℝ → Prop} (h : ∀ᶠ x in tail out, p x) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, (if out then x ≤ -R else R ≤ x) → p x := by
  cases out
  · obtain ⟨a, ha⟩ := eventually_atTop.1 h
    exact ⟨max 0 a, le_max_left _ _, fun x hx ↦ ha x ((le_max_right _ _).trans hx)⟩
  · obtain ⟨a, ha⟩ := eventually_atBot.1 h
    refine ⟨max 0 (-a), le_max_left _ _, fun x hx ↦ ha x (hx.trans ?_)⟩
    simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-a))

/-- C¹ decay of one strip at one end of a height stage of a member, in a chart centred at the end
chord, gives every order of within-derivative at the same rate in the same chart. All inputs other
than `hC1` come from the member: the literal height Hamiltonian, the round structure near the chord
graphs and the generic axes. -/
theorem strip_tail_allOrders {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {s : Finset E} (hs : HeightStage G s)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) (out : Bool)
    {ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞}
    (hx : (if out then o else i).val chordStart ∈ ψ.source)
    (hz : ψ ((if out then o else i).val chordStart) = 0) {rate C : ℝ} (hr : 0 < rate)
    (hC : 0 ≤ C)
    (hC1 : ∀ᶠ x in tail out, ∀ t ∈ Width,
      ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|))
    (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in tail out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ (v u)) Sq (x, t)‖ ≤ B * Real.exp (-rate * |x|) := by
  have hH := P.height s hs
  have hRound := P.ends_round s hs
  have hndA := mixedStageCompatibleCore_nondegenerate G φ a hH s
    (genericHeightAxes_nondegenerate G φ P.axes_generic s)
  let g : mixedStageChord G (P.data s) s := if out then o else i
  let j₁' := chordFlow (P.data s) 1 0 ∘ nativeStageParam s
  have hj₀ := hndA.1
  have hj₁ := chordFlowReverse_lagrangianEmbedding (P.data s) hσ hndA.2.1 1
  have h₀ : range (vertexBraneParam G φ) = G.vertexConstraint :=
    graphBranes_support G φ JainFirst.Floer.V2.Label.vertex
  have h₁ : range (nativeStageParam s) = edgeStage s := nativeStageBrane_support s
  have hj₁' : range j₁' = chordFlow (P.data s) 0 1 ⁻¹' edgeStage s := by
    rw [chordFlowReverse_range (P.data s) hσ, h₁]
  let u' := chordFlowStraightenedStrip hσ u
  have hlow (x : ℝ) : (v u) (x, 0) ∈ range (vertexBraneParam G φ) := by
    rw [h₀]
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter x)
  have hupp (x : ℝ) : (v u) (x, 1) ∈ range j₁' := by
    rw [hj₁']
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter x)
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) Sq := by
    rw [← closedStrip_eq_stripProduct]
    exact u'.smooth
  have hcr := mixedStageCompatibleCore_round_tail_cr G a hH (hRound s) u out
  obtain ⟨p₀, ha⟩ : g.val chordStart ∈ range (vertexBraneParam G φ) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (nativeStageParam s) := h₁.symm ▸ g.property.2.1
  have hjb : j₁' b = g.val chordStart := by
    change chordFlow (P.data s) 1 0 (nativeStageParam s b) = _
    rw [hb, ← chord_eq_flow (P.data s) (hσ).isNondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans (P.data s) (hσ).isNondegenerate,
      chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  exact exists_autonomous_tail_allOrders_exp (hσ).isNondegenerate
    (Native.Slice.Block.productStructure_compatible D).tames hj₀ hj₁ ha hjb hx hz hus out hlim hcr
    hlow hupp hr hC hC1 k

/-- (A) Chart jets with the rate chosen before the strip, strictly above the retained weight. -/
theorem chartEndJets_of_stageWeight {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : HeightStage G s) (i o : mixedStageChord G (P.data s) s) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ChartEndJets G (P.data s) s i o rate := by
  obtain ⟨rate, hr, hδr, ⟨ψi, hxi, hzi, hdi⟩, ⟨ψo, hxo, hzo, hdo⟩⟩ :=
    stageWeight_endDecay G φ P hw hs i o
  refine ⟨rate, hr, hδr, fun out ↦ ?_⟩
  cases out
  · refine ⟨ψi, hxi, hzi, fun u k ↦ ?_⟩
    obtain ⟨C, hC, hev⟩ := hdi u
    obtain ⟨B, hB, hjet⟩ := strip_tail_allOrders G φ P hs u false hxi hzi hr hC hev k
    obtain ⟨R, hR, hray⟩ := exists_ray_of_eventually false hjet
    exact ⟨B, R, hB, hR, fun x t ht hx ↦ hray x hx t ht⟩
  · refine ⟨ψo, hxo, hzo, fun u k ↦ ?_⟩
    obtain ⟨C, hC, hev⟩ := hdo u
    obtain ⟨B, hB, hjet⟩ := strip_tail_allOrders G φ P hs u true hxo hzo hr hC hev k
    obtain ⟨R, hR, hray⟩ := exists_ray_of_eventually true hjet
    exact ⟨B, R, hB, hR, fun x t ht hx ↦ hray x hx t ht⟩

/-- (A) + (B) at a height stage: one rate above `δ` for the pair, chosen before the strip, with
chart jets, ambient jets and the native predicate. -/
theorem pairEndJets_of_heightStage {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : HeightStage G s) (i o : mixedStageChord G (P.data s) s) :
    PairEndJets G φ P δ s i o := by
  obtain ⟨rate, hr, hδr, hchart⟩ := chartEndJets_of_stageWeight G φ P hw hs i o
  have hcoords (u : Strip (P.data s) i o) (out : Bool) :
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞,
        (if out then o else i).val chordStart ∈ ψ.source ∧
        ψ ((if out then o else i).val chordStart) = 0 ∧
        ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ x t, t ∈ Width →
          (if out then x ≤ -R else R ≤ x) →
          ‖iteratedFDerivWithin ℝ k (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|) := by
    obtain ⟨ψ, hx, hz, hb⟩ := hchart out
    exact ⟨ψ, hx, hz, hb u⟩
  refine ⟨rate, hr, hδr, hchart, fun u ↦ ?_, fun u ↦ ?_⟩
  · exact exists_ambientChordJets_of_chordFlow_coordinates (W := Wb) hσ u ι
      (sphereProductInclusion_contMDiff D) rate hr (hcoords u)
  · exact exponentialChordAsymptotics_of_chordFlow_coordinates (W := Wb) hσ u rate hr (hcoords u)

/-- Every stage `s ≠ ∅` of a member with retained weight `δ`: height stages by
`pairEndJets_of_heightStage`; the full stage with disjoint final supports has no chords. -/
theorem memberEndJets_of_stageWeight {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) :
    MemberEndJets G φ P δ := by
  intro s hs i o
  rcases stage_trichotomy G s with h | ⟨h, hd⟩ | hh
  · exact absurd h hs
  · subst h
    have := hw.2.2 hd
    exact isEmptyElim i
  · exact pairEndJets_of_heightStage G φ P hw hh i o

/-- Action `mixed-regularity--selected-end-jets`. -/
theorem selectedEndJetsAction : SelectedEndJetsAction G φ :=
  fun _ _ _ _ P _ hw ↦ memberEndJets_of_stageWeight G φ P hw

/-- (C) For every cap `ε` of the axes and every `δ ∈ (0, ε)`, every member of every class over the
axes has end jets above `δ` at every stage `s ≠ ∅` (through `stageWeight_of_cap`). -/
theorem memberEndJets_of_cap {a : D → Vec3} {ε : ℝ} (hcap : HeightWeightCap G φ a ε) {δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) :
    MemberEndJets G φ P δ :=
  memberEndJets_of_stageWeight G φ P (stageWeight_of_cap G φ hcap hδ hδε P)

/-- (C) Every weight below the cap of generic axes: weight of every member, and end jets above
it. -/
theorem endJetsBelowCap : EndJetsBelowCap G φ := by
  intro a ha
  obtain ⟨ε, hcap⟩ := heightWeightCap_exists G φ ha
  refine ⟨ε, hcap, ?_⟩
  intro δ hδ hδε εL F aL P
  have hw := stageWeight_of_cap G φ hcap hδ hδε P
  exact ⟨hw, memberEndJets_of_stageWeight G φ P hw⟩

/-- (C) The order of choices: axes → cap → local selection at the cap → every member → every stage
`s ≠ ∅` → every chord pair → rate above `δ` → every strip. -/
theorem endJetsOrder : EndJetsOrder G φ := by
  intro a ha
  obtain ⟨ε, hcap, hord⟩ := selectedWeightOrder G φ a ha
  refine ⟨ε, hcap, ?_⟩
  intro εL R hsel
  obtain ⟨rate, hrate, δ, hδ, hδε, F, aL, hR, hP⟩ := hord R hsel
  exact ⟨rate, hrate, δ, hδ, hδε, F, aL, hR,
    fun P ↦ ⟨hP P, memberEndJets_of_stageWeight G φ P (hP P)⟩⟩

/-- The proved content of the action, with the cap and the order of choices. -/
theorem selectedEndJets :
    SelectedEndJetsAction G φ ∧ EndJetsBelowCap G φ ∧ EndJetsOrder G φ :=
  ⟨selectedEndJetsAction G φ, endJetsBelowCap G φ, endJetsOrder G φ⟩

end JainFirst.Unconditional.SelectedEndJets
