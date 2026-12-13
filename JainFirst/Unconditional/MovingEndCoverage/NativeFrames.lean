module

public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.MovingEndFrames.Original
public import JainFirst.Unconditional.MovingEndCoverage.Natural
public import JainFirst.Unconditional.MovingEndFrames.Members

/-! Choose the natural tube family on either of the two actual breaking preglues. -/


@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology MeasureTheory Metric
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 14500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option Elab.async false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance coverageOriginalTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance coverageOriginalTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)
open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "S₀" => Floer.closedStrip
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
local notation "High" => (upperBrane edge hR s).support
local notation "Chord" d:max => HamiltonianChord Datum (Track d chordStart) High
local notation "Low" d:max T:max => lowerTrack G edge hRef Up hUp WB a d T
local notation "Lo" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Hi" => upperEmbedding edge hR s
local notation "mid" => stripTransportMidpoint

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (T₀ δ : ℝ) (c : HilbertParameters × HilbertParameters)

local notation "Data" T:max => translatedData Kplus.family Kminus.family bplus bminus T c
local notation "Moving" i:max o:max => ContinuationStrip (Data T₀) (Low forward T₀)
  (fun _ ↦ High) (i).val (o).val
local notation "Retained" => EndFamilyAt WB forward (Lo forward) Hi K₀ T₀ δ
  Kplus.family Kminus.family bplus bminus c



open JainFirst.Unconditional.ContinuationEquationContinuity

theorem original_natural_family (hδ : 0 ≤ δ) (hT : 0 < T₀)
    {A B : C(Square,Target)} (Y : ℝ → C(Square,Target)) (f : ℝ → ℝ)
    (v : Target) (H : EndTransports A B)
    (hf : ∀ᶠ L in atTop, Nonempty (RotationAt H (Y L) L (f (L/2))))
    (hu : ∀ᶠ L in atTop,
      Y L (mid,mid) = v ∧
      ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y L)) S₀ ∧
      (∀ q, Y L (q,chordStart) ∈ (Low forward T₀) q) ∧
      (∀ q, Y L (q,chordFinish) ∈ High) ∧
      ∀ z ∈ openStrip, 1 < |z.1-f (L/2)| → continuationNativeResidual (Data T₀) (Y L) z = 0) :
    ∃ X : Retained A B Y f, FullFibreReadoutNatural X.bounds.readout := by
  have hSymp : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)
  have hlo (c : ChordInterval) :
      range (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)) =
        cobordismFixedBoundaryLower (profile WB forward 0 c) K₀ := by
    rw [lowerEmbedding_range]
    have hprofile : profile WB forward 0 chordStart = profile WB forward 0 c := by
      simp only [profile, compactClock_zero]
    rw [hprofile, originalMovedLower]
  let lo := Lo forward
  let hi := Hi
  have hclosed₀ : IsClosed (range lo) := by
    have h := JainFirst.Unconditional.ContinuationChordEnds.cylindricalLowerBrane_support_isClosed
      G φ edge P₀ (profile_smooth WB forward 0 chordStart)
    rwa [lowerBrane_support, ← lowerEmbedding_range] at h
  have hclosed₁ : IsClosed (range hi) :=
    JainFirst.Unconditional.ContinuationChordEnds.cylindricalUpperBrane_support_isClosed edge hR s
  obtain ⟨L,_,_,hl,hr,_⟩ := hu.exists
  have h0 : sectionGaugePhysicalMap WB forward T₀ 0 (Y L) (chordStart,chordStart) ∈ range lo := by
    change _ ∈ range (Lo forward)
    rw [hlo chordStart]
    exact (sectionGaugePhysicalMap_lower_iff WB forward T₀ 0 (Y L) chordStart K₀).2 (hl chordStart)
  have h1 : Y L (chordStart,chordFinish) ∈ range hi := hr chordStart
  obtain ⟨n₀,_⟩ := h0
  obtain ⟨n₁,_⟩ := h1
  let _ := Nonempty.intro n₀
  let _ := Nonempty.intro n₁
  refine natural_end_family WB forward lo hi K₀ T₀ δ Kplus.family Kminus.family bplus bminus c
    hSymp.isNondegenerate hδ hT hlo hclosed₀ hclosed₁ Y f (sphereCoords v) H hf ?_
  filter_upwards [hu] with R hR'
  exact ⟨congrArg sphereCoords hR'.1,hR'.2⟩

theorem negative_natural_frames (he : edge ∉ s) (hδ : 0 ≤ δ) (hT : 0 < T₀)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    {i x y : Chord forward} (w : Moving i x) (u : Strip Datum x y) :
    ∃ X : Retained u.map w.map
      (negativeBreakingPreglue (JainFirst.Unconditional.HomotopyEndBreakingPreglue.coordinates
        hQ W s p b forward Kplus he x) w u) (fun t ↦ -t), FullFibreReadoutNatural X.bounds.readout := by
  let C := JainFirst.Unconditional.HomotopyEndBreakingPreglue.coordinates
    hQ W s p b forward Kplus he x
  have hH := retainedData_hamiltonian_zero hQ W s p b
  obtain ⟨R₀,h₀,hAt⟩ := exists_negativeBreakingPreglueAt_of_tail C w u T₀ hT.le
    (negativeExactTail hQ W s p b forward Kplus Kminus bplus bminus hT.le c)
  have hc := negative_held_cut C hH w u hAt
  have hconst (t : ChordInterval) : x.val t = x.val chordStart :=
    JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian Datum hH x t
  obtain ⟨Bu,hu⟩ := autonomous_end_bound hQ W s p b Kplus he u
  obtain ⟨Bw,hw⟩ := moving_end_bound hQ W s p b Kplus Kminus bplus bminus T₀ δ c
    outgoing incoming w
  let Y := negativeBreakingPreglue C w u
  have hs : ∀ᶠ L in atTop, ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y L)) S₀ :=
    (eventually_ge_atTop R₀).mono fun L hL ↦ (hAt.at_length L hL).smooth
  have hn : ∀ᶠ L in atTop, NeckSplice (sphereCoordsC (Y L)) (sphereCoordsC u.map)
      (sphereCoordsC w.map) L (-(L / 2)) :=
    (eventually_ge_atTop R₀).mono fun L hL ↦ negative_neckSplice C w u (hAt.at_length L hL)
  obtain ⟨H,hf⟩ := end_rotations (fun t ↦ -t) Y hc
    (fun t ↦ (u.atInput t).trans (hconst t)) (fun t ↦ (w.atOutput t).trans (hconst t))
    u.smooth w.smooth hu hw hs hn
  refine original_natural_family hQ W s p b Kplus Kminus bplus bminus T₀ δ c hδ hT Y
    (fun t ↦ -t) (w.map (mid,mid)) H hf ?_
  filter_upwards [eventually_ge_atTop R₀] with L hL
  have h := hAt.at_length L hL
  refine ⟨h.central_compact (mid,mid) ?_, h.smooth,h.atLower,h.atUpper,?_⟩
  · change stripParameter (-(L / 2) + 1) ≤ stripTransportMidpoint
    rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hAt.four_le])
  · intro z hz hfar
    exact h.off_splice z hz (by rwa [sub_neg_eq_add] at hfar)

theorem positive_natural_frames (he : edge ∉ s) (hδ : 0 ≤ δ) (hT : 0 < T₀)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    {i x y : Chord forward} (w : Moving x i) (u : Strip Datum y x) :
    ∃ X : Retained w.map u.map
      (positiveBreakingPreglue (JainFirst.Unconditional.HomotopyEndBreakingPreglue.coordinates
        hQ W s p b forward Kplus he x) w u) (fun t ↦ t), FullFibreReadoutNatural X.bounds.readout := by
  let C := JainFirst.Unconditional.HomotopyEndBreakingPreglue.coordinates
    hQ W s p b forward Kplus he x
  have hH := retainedData_hamiltonian_zero hQ W s p b
  obtain ⟨R₀,h₀,hAt⟩ := exists_positiveBreakingPreglueAt_of_tail C w u T₀ hT.le
    (positiveExactTail hQ W s p b forward Kplus Kminus bplus bminus hT.le c)
  have hc := positive_held_cut C hH w u hAt
  have hconst (t : ChordInterval) : x.val t = x.val chordStart :=
    JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian Datum hH x t
  obtain ⟨Bu,hu⟩ := autonomous_end_bound hQ W s p b Kplus he u
  obtain ⟨Bw,hw⟩ := moving_end_bound hQ W s p b Kplus Kminus bplus bminus T₀ δ c
    outgoing incoming w
  let Y := positiveBreakingPreglue C w u
  have hs : ∀ᶠ L in atTop, ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y L)) S₀ :=
    (eventually_ge_atTop R₀).mono fun L hL ↦ (hAt.at_length L hL).smooth
  have hn : ∀ᶠ L in atTop, NeckSplice (sphereCoordsC (Y L)) (sphereCoordsC w.map)
      (sphereCoordsC u.map) L (L / 2) :=
    (eventually_ge_atTop R₀).mono fun L hL ↦ positive_neckSplice C w u (hAt.at_length L hL)
  obtain ⟨H,hf⟩ := end_rotations (fun t ↦ t) Y hc
    (fun t ↦ (w.atInput t).trans (hconst t)) (fun t ↦ (u.atOutput t).trans (hconst t))
    w.smooth u.smooth hw hu hs hn
  refine original_natural_family hQ W s p b Kplus Kminus bplus bminus T₀ δ c hδ hT Y
    (fun t ↦ t) (w.map (mid,mid)) H hf ?_
  filter_upwards [eventually_ge_atTop R₀] with L hL
  have h := hAt.at_length L hL
  refine ⟨h.central_compact (mid,mid) ?_, h.smooth,h.atLower,h.atUpper,?_⟩
  · change stripTransportMidpoint ≤ stripParameter (L / 2 - 1)
    rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hAt.four_le])
  · exact h.off_splice

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
