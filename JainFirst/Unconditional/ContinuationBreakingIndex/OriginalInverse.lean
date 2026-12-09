module

public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeIndex
public import JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse

/-!
# Native coefficient index from the retained original right inverse

The original gluing interface supplies a map into the full completed source,
with range equal to the phase kernel.  These consumers use that literal map
and its given operator-norm bound.  The slice equivalence used internally is
its codomain restriction; no inverse is reselected and no constant is lost.

The conclusion is the actual fixed-datum native coefficient index.  The
separate original retained-atlas index attachment remains open.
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

/-- A fixed recovery consumes the original full-source right inverse and
its exact range, with its original norm bound. -/
theorem exists_actual_native_index_one_of_original_rightInverse
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hδ : 0 ≤ δ)
    (phase : StripW1p δ S.planes 4 →L[ℝ] ℝ) (hPhase : Surjective phase)
    (Q : StripLp (E := X) 4 →L[ℝ] StripW1p δ S.planes 4)
    (hQ : (fderiv ℝ S.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ _)
    (hRange : Q.range = phase.ker)
    {bound : ℝ} (hBound : ‖Q‖ ≤ bound)
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    (u : ContinuationStrip K lower upper input output) (hMap : S.tube.map b = u.map)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hSmallBall : ‖b‖ < fixedRemainderRadius A hδ)
    (hSmall : bound * (2 * fixedRemainderConstant A hδ * ‖b‖) < 1) :
    ∃ C : RecenteredFixedCoefficients S b hb,
      C.tube.map 0 = u.map ∧ C.stateLinearization.IsFredholm ∧
        C.stateLinearization.index = 1 := by
  let E := sliceEquivOfRightInverse (fderiv ℝ S.sectionMap 0) phase Q hQ hRange
  have hSame : phase.ker.subtypeL.comp E.symm.toContinuousLinearMap = Q := by
    ext y
    rfl
  apply exists_actual_nativeLinearization_index_one S hδ phase hPhase E
    (fun _ ↦ rfl) (bound := bound) ?_ b hb u hMap hEnd hSmallBall hSmall
  rwa [hSame]

/-- The whole supplied family retains its original full-source inverses,
phase kernels and corrections.  Only the common neck threshold increases. -/
theorem exists_actual_native_index_neck_of_original_rightInverse
    {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ)
    (phase : ∀ r : Ici T.start, StripW1p δ (T.frames r.val r.property).planes 4 →L[ℝ] ℝ)
    (hPhase : ∀ r : Ici T.start, Surjective (phase r))
    (Q : ∀ r : Ici T.start,
      StripLp (E := X) 4 →L[ℝ] StripW1p δ (T.frames r.val r.property).planes 4)
    (hQ : ∀ r : Ici T.start, (fderiv ℝ (T.frames r.val r.property).sectionMap 0).comp (Q r) =
      ContinuousLinearMap.id ℝ _)
    (hRange : ∀ r : Ici T.start, (Q r).range = (phase r).ker)
    (x : ∀ r : Ici T.start, StripW1p δ (T.frames r.val r.property).planes 4)
    (hCore : ∀ r : Ici T.start, x r ∈ (T.frames r.val r.property).tube.core)
    (u : Ici T.start → ContinuationStrip K lower upper input output)
    (hMap : ∀ r : Ici T.start, (T.frames r.val r.property).tube.map (x r) = (u r).map)
    (hEnd : ∀ r : Ici T.start, ContinuationStripFullEndJets (u r) δ)
    {bound κ C₀ : ℝ}
    (hBound : ∀ r : Ici T.start, ‖Q r‖ ≤ bound)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀)
    (hCorrection : ∀ r : Ici T.start, ‖x r‖ ≤ C₀ * Real.exp (-κ * r.val)) :
    ∃ N : ℝ, T.start ≤ N ∧ ∀ r : Ici T.start, N ≤ r.val →
      ∃ C : RecenteredFixedCoefficients (T.frames r.val r.property) (x r) (hCore r),
        C.tube.map 0 = (u r).map ∧ C.stateLinearization.IsFredholm ∧
          C.stateLinearization.index = 1 := by
  let E (r : Ici T.start) := sliceEquivOfRightInverse
    (fderiv ℝ (T.frames r.val r.property).sectionMap 0) (phase r) (Q r) (hQ r) (hRange r)
  apply exists_actual_native_family_index_one_neck T hδ phase hPhase E
    (fun _ _ ↦ rfl) x hCore u hMap hEnd (bound := bound) ?_ hκ hC₀ hCorrection
  intro r
  have hSame : (phase r).ker.subtypeL.comp (E r).symm.toContinuousLinearMap = Q r := by
    ext y
    rfl
  rw [hSame]
  exact hBound r

end JainFirst.Unconditional.ContinuationBreakingIndex
