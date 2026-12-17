module

public import JainFirst.Pairwise.NativeSelectedStageProfileNonempty
public import JainFirst.Floer.NativeStripFiniteNeckCloseness
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.FiniteStripPhysicalSewnClass
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.StripLevelsMatching
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Original native topology of the same single selected stage profile

The actual growing body cuts and physical outer-neck estimates prove
uniform convergence on the whole compactified strip. A subsequence
contradiction upgrades the result to the entire supplied source sequence
and its original centres: no extra extraction is retained in the output.
The filled map and complete ends of the supplied profile are unchanged.

The original induced strip topology and actual translation quotient then
give convergence of the original shifted representatives and unshifted
quotient points. This is the topology attachment for an already selected
single profile with empty concentration and exhaustive source remainder;
it does not assert that every index-one extraction has that form.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageConvergence

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "SB" stage => nativeStageBrane stage
local notation "hω" => sphereProductForm_isSymplectic Dt

private theorem exists_singleProfile_tendsto_map
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : HamiltonianChord (P.data stage) G.vertexConstraint (edgeStage stage)}
    {u : ℕ → Strip (P.data stage) input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : GraphCoefficients.ActualStageSelectedProfile G u c χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    output = p.output ∧ p.input = input ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n ↦ ((u (σ n)).longitudinalShift (c (σ n))).map) atTop
          (𝓝 p.strip.map) := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (SB stage).model.Boundaryless := by
    change (nativeStageModel stage).Boundaryless; infer_instance
  let : CompactSpace (SB stage).carrier := by
    change CompactSpace (NativeStageCarrier stage); infer_instance
  let : IsManifold (SB stage).model ∞ (SB stage).carrier := (nativeStageBrane_valid stage).1
  let centers : Fin 1 → ℕ → ℝ := fun _ ↦ c
  let profiles : ∀ i, GraphCoefficients.ActualStageSelectedProfile G u (centers i) χ := fun _ ↦ p
  have hOrder : ∀ i j : Fin 1, i < j →
      Tendsto (fun n ↦ centers j n - centers i n) atTop atTop := by
    intro i j hij
    have he : i = j := Subsingleton.elim _ _
    exact (hij.ne he).elim
  have hResidual : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - centers i n|) → (u n).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    exact ⟨R, hR, hTail.mono (fun n hn s hs ↦ hn s (hs 0))⟩
  obtain ⟨hOut, _, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
    hA profiles hOrder hResidual
  change output = p.output at hOut
  change p.input = input at hIn
  refine ⟨hOut, hIn, ?_⟩
  obtain ⟨σ, R, hσ, hR, hRtop, _, _, hCutR, hBody, _, hNeck⟩ :=
    exists_nativeStrip_selected_movingCuts profiles hOrder hResidual
  let a : Fin 1 → ℕ → ℝ := fun _ n ↦ c (σ n) - R n
  let b : Fin 1 → ℕ → ℝ := fun _ n ↦ c (σ n) + R n
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n,
      (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hNeck η hη] with n hn s hs
    apply hn s
    intro i
    change R n ≤ |s - c (σ n)|
    change s ≤ c (σ n) - R n at hs
    exact (by linarith only [hs] : R n ≤ -(s - c (σ n))).trans (neg_le_abs _)
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last 0) n,
      (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hNeck η hη] with n hn s hs
    apply hn s
    intro i
    change R n ≤ |s - c (σ n)|
    change c (σ n) + R n ≤ s at hs
    exact (by linarith only [hs] : R n ≤ s - c (σ n)).trans (le_abs_self _)
  have hL₀ : range (B).embedding = G.vertexConstraint := range_vertexBraneParam G φ
  have hL₁ : range (SB stage).embedding = edgeStage stage := range_nativeStageParam stage
  obtain ⟨hLeft, hRight, _⟩ := nativeStrip_selected_finite_neck_close
    (sphereProductInclusion_isometry Dt) (sphereProductInclusion_isImmersion Dt) hω
    (stageNondegenerate G φ axes F aL P stage) hL₀.symm hL₁.symm
    (ordinaryStage_chordInitial_discrete G φ P stage)
    (u ∘ σ) (fun n ↦ hA (σ n)) a b (fun i ↦ i.elim0)
    hMassL hMassR (fun i ↦ i.elim0) (fun _ ↦ p.input) hCutR
  refine ⟨σ, hσ, Metric.tendsto_nhds.2 fun η hη ↦ ?_⟩
  have hη₂ : 0 < η / 2 := half_pos hη
  filter_upwards [hBody 0 hZ η hη, hLeft (η / 2) hη₂, hRight (η / 2) hη₂,
    Floer.eventually_compact_left_tail p.strip hRtop hη₂,
    Floer.eventually_compact_right_tail p.strip hRtop hη₂]
    with n hnBody hnLeft hnRight hnProfileL hnProfileR
  apply (ContinuousMap.dist_lt_iff hη).2
  rintro ⟨x, t⟩
  rcases param_cases x with rfl | rfl | ⟨s, rfl⟩
  · change dist (((u (σ n)).longitudinalShift (c (σ n))).map (chordStart, t))
      (p.strip.map (chordStart, t)) < η
    rw [((u (σ n)).longitudinalShift (c (σ n))).atOutput, p.strip.atOutput,
      congrArg (fun q : HamiltonianChord (P.data stage) G.vertexConstraint (edgeStage stage) ↦ q.val t) hOut,
      dist_self]
    exact hη
  · change dist (((u (σ n)).longitudinalShift (c (σ n))).map (chordFinish, t))
      (p.strip.map (chordFinish, t)) < η
    rw [((u (σ n)).longitudinalShift (c (σ n))).atInput, p.strip.atInput, hIn,
      dist_self]
    exact hη
  rw [Strip.longitudinalShift_map, compactStripShift_finite]
  by_cases hsL : s ≤ -R n
  · have hs : stripParameter (s + c (σ n)) ≤ stripParameter (a 0 n) :=
      stripParameter_strictMono.monotone (by dsimp [a]; linarith only [hsL])
    have h₁ := hnLeft _ hs t
    have h₂ := hnProfileL _ (stripParameter_strictMono.monotone hsL) t
    rw [congrArg (fun q : HamiltonianChord (P.data stage) G.vertexConstraint (edgeStage stage) ↦ q.val t)
      hOut.symm] at h₂
    exact (dist_triangle _ (output.val t) _).trans_lt (by
      rw [dist_comm (output.val t)]
      exact (add_lt_add h₁ h₂).trans_eq (add_halves η))
  by_cases hsR : R n ≤ s
  · have hs : stripParameter (b (Fin.last 0) n) ≤ stripParameter (s + c (σ n)) :=
      stripParameter_strictMono.monotone (by dsimp [b]; linarith only [hsR])
    have h₁ := hnRight _ hs t
    have h₂ := hnProfileR _ (stripParameter_strictMono.monotone hsR) t
    rw [congrArg (fun q : HamiltonianChord (P.data stage) G.vertexConstraint (edgeStage stage) ↦ q.val t)
      hIn] at h₂
    exact (dist_triangle _ (input.val t) _).trans_lt (by
      rw [dist_comm (input.val t)]
      exact (add_lt_add h₁ h₂).trans_eq (add_halves η))
  exact hnBody s ⟨(lt_of_not_ge hsL).le, (lt_of_not_ge hsR).le⟩ t

/-- A single actual empty-concentration profile determines the full exterior
chords and the compactified-map limit of the entire original translated
sequence. The supplied profile and centre sequence are retained exactly. -/
theorem ordinaryStage_singleProfile_tendsto_map
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : HamiltonianChord (P.data stage) G.vertexConstraint (edgeStage stage)}
    {u : ℕ → Strip (P.data stage) input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : GraphCoefficients.ActualStageSelectedProfile G u c χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    output = p.output ∧ p.input = input ∧
      Tendsto (fun n ↦ ((u n).longitudinalShift (c n)).map) atTop (𝓝 p.strip.map) := by
  obtain ⟨hOut, hIn, _⟩ := exists_singleProfile_tendsto_map G φ P p hA hZ hSmall
  refine ⟨hOut, hIn, Metric.tendsto_nhds.2 fun η hη ↦ ?_⟩
  by_contra hb
  obtain ⟨σ, hσ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  let p' := p.subsequence hσ.tendsto_atTop
  have hSmall' : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - (c ∘ σ) n| → ((u ∘ σ) n).longitudinalWindowMass r 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    exact ⟨R, hR, hσ.tendsto_atTop.eventually hTail⟩
  obtain ⟨_, _, τ, _, hMap⟩ := exists_singleProfile_tendsto_map G φ P p'
    (fun n ↦ hA (σ n)) hZ hSmall'
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hMap η hη).exists
  exact (hBad (τ n)) hn

/-- The same filled profile is a genuine same-ended original strip, and
the entire shifted source converges to it in the specified native topology.
The unshifted source points converge in the original translation quotient. -/
theorem ordinaryStage_singleProfile_tendsto_quotient
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : HamiltonianChord (P.data stage) G.vertexConstraint (edgeStage stage)}
    {u : ℕ → Strip (P.data stage) input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : GraphCoefficients.ActualStageSelectedProfile G u c χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hu : ∀ n, (u n).Nonstationary) (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    ∃ (v : Strip (P.data stage) input output) (hv : v.Nonstationary),
      v.map = p.strip.map ∧
        Tendsto (fun n ↦ (u n).longitudinalShift (c n)) atTop (𝓝 v) ∧
        Tendsto (fun n ↦ stripPoint (P.data stage) input output ⟨u n, hu n⟩)
          atTop (𝓝 (stripPoint (P.data stage) input output ⟨v, hv⟩)) := by
  obtain ⟨hOut, hIn, hMap⟩ := ordinaryStage_singleProfile_tendsto_map G φ P p hA hZ hSmall
  let v : Strip (P.data stage) input output := {
    p.strip with
    atOutput := fun t ↦ by rw [p.strip.atOutput, ← hOut]
    atInput := fun t ↦ by rw [p.strip.atInput, hIn] }
  have hv : v.Nonstationary :=
    ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ p hZ
  have hStrip : Tendsto (fun n ↦ (u n).longitudinalShift (c n)) atTop (𝓝 v) := by
    rw [(IsInducing.induced (fun w : Strip (P.data stage) input output ↦ w.map)).tendsto_nhds_iff]
    exact hMap
  refine ⟨v, hv, rfl, hStrip, ?_⟩
  let w (n : ℕ) : {w : Strip (P.data stage) input output // w.Nonstationary} :=
    shiftNativeStrip (P.data stage) input output (c n) ⟨u n, hu n⟩
  have hw : Tendsto w atTop (𝓝 ⟨v, hv⟩) := by
    rw [tendsto_subtype_rng]
    exact hStrip
  have hq := ((isQuotientMap_stripPoint (P.data stage) input output).continuous.tendsto ⟨v, hv⟩).comp hw
  simpa only [Function.comp_def, w, stripPoint_shiftNativeStrip] using hq

end JainFirst.Pairwise.NativeSelectedStageConvergence
