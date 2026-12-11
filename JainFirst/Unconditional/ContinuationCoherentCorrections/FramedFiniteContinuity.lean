module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite
public import JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity

/-!
# Continuity of the once-selected finite original correction family

The common family is constructed by `nonempty_finiteFramedCorrections`.
This file proves its continuity in each original member's source gauges.
It selects no second correction family and assumes no continuity of the
original inverses.  The remaining geometric inputs are the original
equation-continuity certificate and the original physical phase clause.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {ι : Type} {X H M Amb Feature : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, FiniteDimensional ℝ (X i)]
  [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners ℝ (X i) (H i)}
  [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, NormedAddCommGroup (Amb i)] [∀ i, NormedSpace ℝ (Amb i)]
  [∀ i, NormedAddCommGroup (Feature i)] [∀ i, NormedSpace ℝ (Feature i)]
  [∀ i, ProperSpace (Feature i × (Point →L[ℝ] Feature i))]
  {form : ∀ i, SmoothTwoForm (I i) (M i)}
  {K : ∀ i, ContinuationData (form i)} {δ : ℝ}
  {lower upper : ∀ i, ChordInterval → Set (M i)}
  {lowerBrane upperBrane : ∀ i, ChordInterval → BraneData (I i) (M i)}
  {incl : ∀ i, SmoothEmbedding (I i) 𝓘(ℝ, Amb i) ∞ (M i) (Amb i)}
  {input output : ∀ i, C(ChordInterval, M i)}
  {preglue : ∀ i, ℝ → C(Square, M i)}
  {T : ∀ i, BreakingFrameFamily (incl i) (Feature i) (K i) δ
    (lower i) (upper i) (lowerBrane i) (upperBrane i) (input i) (output i) (preglue i)}
  {phase : ∀ i, ∀ R : Ici (T i).start, framedSource (T i) R →L[ℝ] ℝ}
  {A : ∀ i, FramedSliceInverse (T i) (phase i)} {hδ : 0 ≤ δ}

namespace FiniteFramedCorrections

variable (S : FiniteFramedCorrections T phase A hδ)

/-- Read the same selected state at any neck beyond the common threshold. -/
def correctionAt (i : ι) (R : ℝ) (hR : S.family.threshold ≤ R) :
    framedSource (T i) ⟨R, (S.frames_start_le_threshold i).trans hR⟩ :=
  S.family.correction ⟨i, ⟨R, (S.inverse_neck_le_threshold i).trans hR⟩⟩ hR

/-- Every original phase-continuity neighbourhood of a base neck carries
the same finite-family corrections continuously.  The common radius and
the common contraction constants are those selected before the member. -/
theorem continuous_correctionAt (i : ι) {a : Ici (T i).start}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).planes) a)
    (hOriginal : HasLocalGaugeNativeC1
      (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ)
    {P : Type*} [TopologicalSpace P]
    (j : P → G.neighborhood) (hj : Continuous j)
    (hNeck : ∀ p : P, S.family.threshold ≤ (j p).val.val)
    (hPhase : Continuous (fun p ↦ (phase i (j p).val).comp
      ((G.gauge (j p)).sourceEquiv δ hδ 4).toContinuousLinearMap))
    (hPhase_ne : ∀ p, phase i (j p).val ≠ 0) :
    Continuous (fun p ↦ ((G.gauge (j p)).sourceEquiv δ hδ 4).symm
      (S.correctionAt i (j p).val.val (hNeck p))) := by
  let ray (p : P) : Ici (A i).neck :=
    ⟨(j p).val.val, (S.inverse_neck_le_threshold i).trans (hNeck p)⟩
  let idx (p : P) : FramedFiniteParameter T phase A := ⟨i, ray p⟩
  let inverse (p : P) := (A i).inverse (ray p)
  let state (p : P) := S.correctionAt i (j p).val.val (hNeck p)
  apply continuous_original_corrections
    (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ hOriginal
    j hj inverse (fun p ↦ phase i (j p).val)
    S.family.inverseBound_pos.le S.family.remainderConstant_nonneg
    (fun p ↦ S.family.right_inverse (idx p))
    (fun p ↦ S.family.inverse_bound (idx p))
    (fun p ↦ S.family.quadratic (idx p)) S.family.small
    (fun p ↦ (A i).range_eq (ray p)) hPhase hPhase_ne state
  · intro p
    obtain ⟨_, hBall, _, _, hZero, _, _, _⟩ :=
      S.family.correction_spec (idx p) (hNeck p)
    exact ⟨hBall, S.correction_phase_zero (idx p) (hNeck p), hZero⟩
  · intro p
    obtain ⟨_, _, hRegion, _, _, _, _, _⟩ :=
      S.family.correction_spec (idx p) (hNeck p)
    exact hRegion
  · intro p
    obtain ⟨_, _, _, _, _, _, hInterior, _⟩ :=
      S.family.correction_spec (idx p) (hNeck p)
    exact hInterior.trans (half_lt_self S.family.radius_pos)

end FiniteFramedCorrections

end JainFirst.Unconditional.ContinuationCoherentCorrections
