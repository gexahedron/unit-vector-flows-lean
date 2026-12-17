module
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.FixedContinuationInverse.Attachment
public import JainFirst.Unconditional.MovingEndFrames.Shifts

/-! The comparison is constant only on the chosen end. Both relevant patches lie wholly in that end. -/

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

local instance fixStableFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixStableJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixStableJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition

def fixedEnd (D : ContinuationData form) (P : StripData form)
    (lo hi : ChordInterval → Set M) (l h : ChordInterval → BraneData I M)
    (L H : BraneData I M) (d : Bool) : Prop :=
  ∃ r : ℝ, ∀ s, (if d then r < s else s < -r) →
    lo (stripParameter s) = L.support ∧ hi (stripParameter s) = H.support ∧
    l (stripParameter s) = L ∧ h (stripParameter s) = H ∧
    ∀ t y, D.complexStructure.tangentEndomorphism ((s,t),y) =
      P.complexStructure.tangentEndomorphism (t,y) ∧ D.hamiltonian ((s,t),y) = P.hamiltonian (t,y)

variable (d : Bool) {L' H' : BraneData I M}

theorem eventually_on_side (r : ℝ) :
    ∀ᶠ R in atTop, ∀ z : Point,
      z ∈ spatialSpliceFramePatch R (outerIndex d) ∨ z ∈ spatialSpliceFramePatch R 1 →
      let s := (z+(breakingCenter d R,0)).1
      if d then r < s else s < -r := by
  filter_upwards [far (r := r) d,eventually_gt_atTop 0] with R hR hr z hz
  have ha := hR z hz
  have hb := (shifted_patch_far 1 hr d hz).2
  intro t
  change r < |t| at ha
  change breakingSlope d 1 = (if 0 ≤ t then (1:ℝ) else -1) at hb
  cases d
  · have hn : t < 0 := by
      by_contra! h
      norm_num [breakingSlope,h] at hb
    rw [abs_of_neg hn] at ha
    change t < -r
    linarith
  · have hn : 0 ≤ t := by
      by_contra h
      norm_num [breakingSlope,h] at hb
    rw [abs_of_nonneg hn] at ha
    exact ha

theorem fixedEnd.inner
    (h : fixedEnd D P₀ lower upper lowerBrane upperBrane L' H' d) :
    ∀ᶠ R in atTop, ∀ z ∈ domain d R,
      lower (stripParameter z.1) = L'.support ∧ upper (stripParameter z.1) = H'.support ∧
      lowerBrane (stripParameter z.1) = L' ∧ upperBrane (stripParameter z.1) = H' ∧
      ∀ t y, D.complexStructure.tangentEndomorphism ((z.1,t),y) =
        P₀.complexStructure.tangentEndomorphism (t,y) ∧ D.hamiltonian ((z.1,t),y) = P₀.hamiltonian (t,y) := by
  obtain ⟨r,hr⟩ := h
  filter_upwards [eventually_on_side d r] with R hR z hz
  apply hr
  simpa only [sub_add_cancel] using hR (z-(breakingCenter d R,0)) (Or.inr hz)

theorem fixedEnd.outer
    (h : fixedEnd D P₀ lower upper lowerBrane upperBrane L' H' d) :
    ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex d),
      let y := z+(breakingCenter d R,0)
      AgreesAt D (ContinuationData.ofStripData P₀) y (y+(breakingShift d (2*R),0)) ∧
      lowerBrane (stripParameter y.1) = L' ∧ upperBrane (stripParameter y.1) = H' := by
  obtain ⟨r,hr⟩ := h
  filter_upwards [eventually_on_side d r] with R hR z hz
  intro y
  obtain ⟨_,_,a,b,e⟩ := hr y.1 (hR z (Or.inl hz))
  refine ⟨⟨?_,?_⟩,a,b⟩
  · intro x
    change D.hamiltonian (y,x) = P₀.hamiltonian ((y+(breakingShift d (2*R),0)).2,x)
    rw [Prod.snd_add, add_zero]
    exact (e y.2 x).2
  · intro x
    rw [JainFirst.Unconditional.RelativeIdentityRegularity.identity_complexStructure,
      Prod.snd_add, add_zero]
    exact (e y.2 x).1

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
