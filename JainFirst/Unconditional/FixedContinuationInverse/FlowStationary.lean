module
public import JainFirst.Unconditional.FixedContinuationInverse.FlowCompare
public import JainFirst.Unconditional.CompactEndInverse.Spectral
public import JainFirst.Unconditional.CompactEndInverse.Combine
import all JainFirst.Native.BlockF2ClosedCore

/-! Identify the actual trace planes and the invertible stationary block on the interior patch. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance fixFlowStationaryFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixFlowStationaryJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixFlowStationaryJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.FixedContinuationInverse

namespace BreakingNeck

variable {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  {T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y}
  {P₀ : StripData form} {L₀ L₁ : Set M} {x₀ y₀ : HamiltonianChord P₀ L₀ L₁}
  {u : Strip P₀ x₀ y₀} {hδ : 0 ≤ δ} {side : Bool}

set_option quotPrecheck false
local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Floer.V4

variable [BoundarylessManifold I M] [CompactSpace M] {g : HamiltonianChord P₀ L₀ L₁}
  (W : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y)
  (d : Bool) (Z : MiddleChart P₀ g) (hω : form.IsSymplectic)

local notation "S₀" => Floer.closedStrip
local notation "Ω" T:max => domain d T
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate hω
local notation "Triple" => (E × E × E)

theorem flow_stationary (hsmall : flowSmall W d Z hω) (hv : vertical W.coefficients)
    (L' H' : BraneData I M) [L'.model.Boundaryless] [H'.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L'.model L'.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H'.model H'.embedding)
    (hs : L'.support = L₀) (ht : H'.support = L₁)
    {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization P₀ L' H' (chordFlow P₀ 0) g gap)
    (he : fixedEnd D P₀ lower upper lowerBrane upperBrane L' H' d) :
    ∃ B : EndPatch E (fun T ↦ (atDouble W T).planes) (fun T ↦ (atDouble W T).stateSymbol)
      d δ 1, (stripJetOperator 0 B.X 4 B.A).IsInvertible := by
  let N := Z
  obtain ⟨M₀,hm,hds,hI⟩ :=
    N.signed_at_chord hω L' H' hl hu hs ht
      ((abs_breakingSlope d hδ).trans_lt hg) hSpec
  obtain ⟨B,hB,hcontrol⟩ := flow_control W d Z hω hsmall hv
  let c := breakingCenter d
  let b := fun T (z : Point) ↦ N.fromModel hND (atDouble W T).tube (z+(c T,0))
  let a := fun T (z : Point) ↦ N.toModel hND (atDouble W T).tube (z+(c T,0))
  refine ⟨⟨N.planes,_,hds,b,a,B,B,B,B,hB,hB,hB,hB,?_,
    flow_compare W d Z hω hsmall hv he hδ M₀ hm⟩,hI⟩
  filter_upwards [hcontrol,hsmall 1 zero_lt_one,he.inner d] with T hc h hR
  let S := atDouble W T
  have hmap : MapsTo (fun z : Point ↦ z+(c T,0))
      (spatialSpliceFramePatch T 1 ∩ S₀) ((Ω T) ∩ S₀) := by
    intro z hz
    refine ⟨shift_mem hz.1,?_⟩
    change (z+(c T,0)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz.2
  have htrace (r : ℝ) (hz : (r,0) ∈ spatialSpliceFramePatch T 1) :
      (MapsTo (b T (r,0)) (N.planes false r) (S.planes false (r+c T)) ∧
        MapsTo (a T (r,0)) (S.planes false (r+c T)) (N.planes false r)) ∧
      (MapsTo (b T (r,1)) (N.planes true r) (S.planes true (r+c T)) ∧
        MapsTo (a T (r,1)) (S.planes true (r+c T)) (N.planes true r)) := by
    have hz₀ : (r+c T,(0:ℝ)) ∈ (Ω T) ∩ S₀ := by
      have hh := hmap (x := (r,0)) ⟨hz,show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩
      simpa only [Prod.mk_add_mk,add_zero] using hh
    have hz₁ : (r+c T,(1:ℝ)) ∈ (Ω T) ∩ S₀ := by
      have hh := hmap (x := (r,1)) ⟨hz,show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩⟩
      simpa only [Prod.mk_add_mk,add_zero] using hh
    obtain ⟨h₀,h₁,h₀',h₁',_⟩ := hR _ hz₀.1
    have low : stripMap (S.tube.map 0) (r+c T,0) ∈ L₀ := by
      rw [← hs,← h₀]
      change S.tube.map 0 (stripParameter _,chordParameter 0) ∈ _
      rw [show chordParameter (0 : ℝ) = chordStart from projIcc_of_mem zero_le_one chordStart.property]
      exact (S.full_sides _ S.tube.zero_mem_region _).1
    have high : stripMap (S.tube.map 0) (r+c T,1) ∈ L₁ := by
      rw [← ht,← h₁]
      change S.tube.map 0 (stripParameter _,chordParameter 1) ∈ _
      rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_of_mem zero_le_one chordFinish.property]
      exact (S.full_sides _ S.tube.zero_mem_region _).2
    have hlow := N.lower_planes S.tube hω _ hl hs _ low
      (by rw [← h₀']; exact S.lower_tangent 0 S.tube.zero_mem_core _) (h _ hz₀).1
    have hhigh := N.upper_planes S.tube hω _ hu ht _ high
      (by rw [← h₁']; exact S.upper_tangent 0 S.tube.zero_mem_core _) (h _ hz₁).1
    simpa only [b,a,Prod.mk_add_mk,add_zero,MiddleChart.planes,S] using And.intro hlow hhigh
  refine ⟨hc.2.1.comp (contDiff_id.add contDiff_const).contDiffOn hmap,
    hc.1.comp (contDiff_id.add contDiff_const).contDiffOn hmap,
    fun r ↦ ⟨fun hz ↦ (htrace r hz).1.1,fun hz ↦ (htrace r hz).2.1⟩,
    fun r ↦ ⟨fun hz ↦ (htrace r hz).1.2,fun hz ↦ (htrace r hz).2.2⟩,?_,?_⟩
  · intro z hz x
    exact (N.invertible hND S.tube (hmap hz).2 (h _ (hmap hz)).1).inverse_apply_self x
  · intro z hz
    have ho : z+(c T,0) ∈ Floer.openStrip := by
      change (z+(c T,0)).2 ∈ Ioo (0:ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz.2
    have hw := hc.2.2 _ ⟨shift_mem hz.1,ho⟩
    unfold b a
    rw [fderiv_comp_add_right,fderiv_comp_add_right]
    exact ⟨hw.2.2.1,hw.2.2.2.1,hw.1,hw.2.1⟩


end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
