module

public import JainFirst.Unconditional.ContinuationBreakingIndex.Family
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection

/-!
# Index one for the actual native coefficient linearization

The same small corrected state supplies a genuine completed native section
centred at its literal recovered map.  Its state linearization is Fredholm
of index one.  A common later neck works for the whole supplied family.

This proves the fixed-datum coefficient realization.  The original blueprint
action additionally requires identification with the retained original
continuation atlas (`RetainedNativeChart.stateLinearization`); that separate
parameter-family and zero-neighbourhood attachment is not assumed here.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingNonlinear
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F}
  {centre : C(ChordInterval × ChordInterval, M)}

/-- The literal native recovery has an actual normalized coefficient
section of full index one, on the same weight and trace planes. -/
theorem exists_actual_nativeLinearization_index_one
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hδ : 0 ≤ δ)
    (phase : StripW1p δ S.planes 4 →L[ℝ] ℝ) (hPhase : Surjective phase)
    (Q : phase.ker ≃L[ℝ] StripLp (E := X) 4)
    (hQ : ∀ v : phase.ker, (fderiv ℝ S.sectionMap 0) v.val = Q v)
    {bound : ℝ} (hBound : ‖phase.ker.subtypeL.comp Q.symm.toContinuousLinearMap‖ ≤ bound)
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    (u : ContinuationStrip K lower upper input output) (hMap : S.tube.map b = u.map)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hSmallBall : ‖b‖ < fixedRemainderRadius A hδ)
    (hSmall : bound * (2 * fixedRemainderConstant A hδ * ‖b‖) < 1) :
    ∃ C : RecenteredFixedCoefficients S b hb,
      C.tube.map 0 = u.map ∧ C.stateLinearization.IsFredholm ∧
        C.stateLinearization.index = 1 := by
  obtain ⟨C, hCentre, hL⟩ :=
    exists_actual_nativeLinearization_of_recovered S b hb u hMap hEnd
  refine ⟨C, hCentre, ?_⟩
  rw [hL]
  exact framedSection_index_one_of_small_state S hδ phase hPhase Q hQ
    hBound hSmallBall hSmall

/-- One later neck gives index one in actual fixed-datum native coefficient
sections at every member of the supplied correction family.  The original
frames, phase, inverse, corrections and native maps are never reselected. -/
theorem exists_actual_native_family_index_one_neck
    {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ)
    (phase : ∀ r : Ici T.start, StripW1p δ (T.frames r.val r.property).planes 4 →L[ℝ] ℝ)
    (hPhase : ∀ r : Ici T.start, Surjective (phase r))
    (Q : ∀ r : Ici T.start, (phase r).ker ≃L[ℝ] StripLp (E := X) 4)
    (hQ : ∀ r : Ici T.start, ∀ v : (phase r).ker,
      (fderiv ℝ (T.frames r.val r.property).sectionMap 0) v.val = Q r v)
    (x : ∀ r : Ici T.start, StripW1p δ (T.frames r.val r.property).planes 4)
    (hCore : ∀ r : Ici T.start, x r ∈ (T.frames r.val r.property).tube.core)
    (u : Ici T.start → ContinuationStrip K lower upper input output)
    (hMap : ∀ r : Ici T.start, (T.frames r.val r.property).tube.map (x r) = (u r).map)
    (hEnd : ∀ r : Ici T.start, ContinuationStripFullEndJets (u r) δ)
    {bound κ C₀ : ℝ}
    (hBound : ∀ r : Ici T.start, ‖(phase r).ker.subtypeL.comp (Q r).symm.toContinuousLinearMap‖ ≤ bound)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀)
    (hCorrection : ∀ r : Ici T.start, ‖x r‖ ≤ C₀ * Real.exp (-κ * r.val)) :
    ∃ N : ℝ, T.start ≤ N ∧ ∀ r : Ici T.start, N ≤ r.val →
      ∃ C : RecenteredFixedCoefficients (T.frames r.val r.property) (x r) (hCore r),
        C.tube.map 0 = (u r).map ∧ C.stateLinearization.IsFredholm ∧
          C.stateLinearization.index = 1 := by
  obtain ⟨N, hN, hIndex⟩ := exists_framed_family_index_one_neck T hδ
    phase hPhase Q hQ x hBound hκ hC₀ hCorrection
  refine ⟨N, hN, fun r hr ↦ ?_⟩
  obtain ⟨C, hCentre, hL⟩ := exists_actual_nativeLinearization_of_recovered
    (T.frames r.val r.property) (x r) (hCore r) (u r) (hMap r) (hEnd r)
  refine ⟨C, hCentre, ?_⟩
  rw [hL]
  exact hIndex r hr

end JainFirst.Unconditional.ContinuationBreakingIndex
