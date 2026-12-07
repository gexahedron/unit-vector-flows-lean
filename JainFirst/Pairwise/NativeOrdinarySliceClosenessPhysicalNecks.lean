module

public import JainFirst.Pairwise.NativeSelectedStageProfileMatching
public import JainFirst.Floer.HamiltonianBreakNeckCloseness
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary

/-!
The actual physical ordinary-stage map stays close to the exact three chords on
the full complementary necks. The middle neck is anchored to the
given left profile; the outer necks are anchored at the original ends.
Neither a change of weight nor a change of the two nominal centres
occurs in this confinement estimate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 StripCompactness Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "CI" => ChordInterval
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}

local notation "D" => P.data stage
local notation "hω" => sphereProductForm_isSymplectic (Dart E)

/-- From vanishing local masses on the three entire necks, recover
physical closeness to their three prescribed full chords. -/
theorem eventually_ordinary_prescribed_physical_necks
    (w : ℕ → Strip D input output) (u : Strip D middle output)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (a b R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (horder : ∀ n, a n + R n ≤ b n - R n)
    (hBodyL : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((w n).slice (s + a n) t) (u.slice s t) < ε)
    (hMass : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ twoLevelRealNeckSet (a n) (b n) (R n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (w n).complexDensity z) < ε) :
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ≤ a n - R n, ∀ t : CI,
      dist ((w n).slice s t) (output.val t) < ε) ∧
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ≥ b n + R n, ∀ t : CI,
      dist ((w n).slice s t) (input.val t) < ε) ∧
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n + R n) (b n - R n), ∀ t : CI,
      dist ((w n).slice s t) (middle.val t) < ε) := by
  let B := graphBranes G φ Floer.V2.Label.vertex
  let S := nativeStageBrane stage
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace B.carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold B.model ∞ B.carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : S.model.Boundaryless := by change (nativeStageModel stage).Boundaryless; infer_instance
  let : CompactSpace S.carrier := by change CompactSpace (NativeStageCarrier stage); infer_instance
  let : IsManifold S.model ∞ S.carrier := (nativeStageBrane_valid stage).1
  have hL₀ : G.vertexConstraint = range B.embedding := (range_vertexBraneParam G φ).symm
  have hL₁ : edgeStage stage = range S.embedding := (range_nativeStageParam stage).symm
  have h₀ := (graphBranes_valid G φ Floer.V2.Label.vertex).2.1
  have h₁ := (nativeStageBrane_valid stage).2.1
  have hc₀ : IsCompact G.vertexConstraint := hL₀ ▸ isCompact_range h₀.isSmoothEmbedding.isEmbedding.continuous
  have hc₁ : IsClosed (edgeStage stage) := (hL₁ ▸ isCompact_range h₁.isSmoothEmbedding.isEmbedding.continuous).isClosed
  have hDisc : IsDiscrete (G.vertexConstraint ∩ chordFlow D 0 1 ⁻¹' edgeStage stage) :=
    ordinaryStage_chordInitial_discrete G φ P stage
  have hwidth := hamiltonianStrip_inverse_flow_width_of_local_mass
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    hω h₀ h₁ hL₀ hL₁ w hA hMass
  have hWidth' : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ twoLevelNeckSet (a n) (b n) (R n), ∀ t : CI,
      dist (chordFlow D t.val 0 ((w n).map (s,t))) ((w n).map (s,chordStart)) < η := by
    intro η hη
    filter_upwards [hwidth η hη] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · change dist (chordFlow D t.val 0 ((w n).map (chordStart,t)))
        ((w n).map (chordStart,chordStart)) < η
      rw [(w n).atOutput,(w n).atOutput,← chord_eq_flow D (hω).isNondegenerate output t,
        chordFlow_trans D (hω).isNondegenerate,chordFlow_self,dist_self]
      exact hη
    · change dist (chordFlow D t.val 0 ((w n).map (chordFinish,t)))
        ((w n).map (chordFinish,chordStart)) < η
      rw [(w n).atInput,(w n).atInput,← chord_eq_flow D (hω).isNondegenerate input t,
        chordFlow_trans D (hω).isNondegenerate,chordFlow_self,dist_self]
      exact hη
    apply hn x ?_ t
    rcases hs with (hs | hs) | hs
    · exact Or.inl (Or.inl (stripParameter_strictMono.le_iff_le.mp hs))
    · exact Or.inl (Or.inr ⟨stripParameter_strictMono.le_iff_le.mp hs.1,
        stripParameter_strictMono.le_iff_le.mp hs.2⟩)
    · exact Or.inr (stripParameter_strictMono.le_iff_le.mp hs)
  let c (n : ℕ) := stripParameter (a n + R n)
  let d (n : ℕ) := stripParameter (b n - R n)
  have hc : Continuous (fun t : CI ↦ u.map (t,chordStart)) :=
    u.map.continuous.comp (continuous_id.prodMk continuous_const)
  have hlim : Tendsto (fun n ↦ u.map (stripParameter (R n),chordStart)) atTop
      (𝓝 (middle.val chordStart)) := by
    simpa only [Function.comp_def,u.atInput] using
      hc.continuousAt.tendsto.comp (stripParameter_tendsto_atTop.comp hR)
  have hAnchor : Tendsto (fun n ↦ (w n).map (c n,chordStart)) atTop (𝓝 (middle.val chordStart)) := by
    apply Metric.tendsto_nhds.2
    intro η hη
    filter_upwards [hR.eventually (eventually_ge_atTop (0 : ℝ)),
      hBodyL (η / 2) (half_pos hη),Metric.tendsto_nhds.1 hlim (η / 2) (half_pos hη)] with n hn hb hl
    have h := hb (R n) ⟨by linarith,le_rfl⟩ chordStart
    change dist ((w n).map (stripParameter (R n + a n),chordStart))
      (u.map (stripParameter (R n),chordStart)) < η / 2 at h
    rw [add_comm (R n)] at h
    exact (dist_triangle _ (u.map (stripParameter (R n),chordStart)) _).trans_lt
      (by linarith only [h,hl])
  have hMid := hamiltonianStrip_eventually_connectedNeck_close_of_inverse_flow_width
    (hω).isNondegenerate hc₀ hc₁ hDisc middle w (fun n ↦ Icc (c n) (d n)) c
    (Eventually.of_forall fun n ↦ ⟨isPreconnected_Icc,left_mem_Icc.2 (stripParameter_strictMono.monotone (horder n))⟩)
    hAnchor (fun η hη ↦ (hWidth' η hη).mono fun n hn s hs ↦ hn s (Or.inl (Or.inr hs)))
  obtain ⟨hLeft,hRight⟩ := hamiltonianStrip_eventually_exterior_close_of_inverse_flow_width
    (hω).isNondegenerate hc₀ hc₁ hDisc w (fun n ↦ stripParameter (a n - R n))
    (fun n ↦ stripParameter (b n + R n))
    (fun η hη ↦ (hWidth' η hη).mono fun n hn s hs ↦ hn s (Or.inl (Or.inl hs)))
    (fun η hη ↦ (hWidth' η hη).mono fun n hn s hs ↦ hn s (Or.inr hs))
  exact ⟨fun η hη ↦ (hLeft η hη).mono fun n hn s hs t ↦
      hn _ (stripParameter_strictMono.monotone hs) t,
    fun η hη ↦ (hRight η hη).mono fun n hn s hs t ↦
      hn _ (stripParameter_strictMono.monotone hs) t,
    fun η hη ↦ (hMid η hη).mono fun n hn s hs t ↦
      hn _ ⟨stripParameter_strictMono.monotone hs.1,stripParameter_strictMono.monotone hs.2⟩ t⟩

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.eventually_ordinary_prescribed_physical_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.eventually_ordinary_prescribed_physical_necks
