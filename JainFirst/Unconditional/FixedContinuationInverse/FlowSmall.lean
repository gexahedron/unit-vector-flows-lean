module
public import JainFirst.Unconditional.FixedContinuationInverse.FlowControl
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationChordEnds.Families
import all JainFirst.Native.BlockF2ClosedCore

/-! Undo the Hamiltonian on the growing central window of the very same preglue. -/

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

local instance fixFlowSmallFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixFlowSmallJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixFlowSmallJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationBreakingZeroReadback

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fixed_flow_small [FiniteDimensional ℝ V]
    {F₀ G₀ : ContinuationData form}
    (hRate : EndpointRateSupplier P₀ L₀ L₁ 0)
    {l r : ℝ} (hF : F₀.ExactOnStripData P₀ (Ici l)) (hG : G₀.ExactOnStripData P₀ (Iic r))
    {a b : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P₀ L₀ L₁ g.val V)
    (u : ContinuationStrip F₀ (fun _ ↦ L₀) (fun _ ↦ L₁) g.val a)
    (v : ContinuationStrip G₀ (fun _ ↦ L₀) (fun _ ↦ L₁) b g.val)
    (hFlow : ∀ t ∈ Icc (0:ℝ) 1, C.flow t = chordFlow P₀ 0 t)
    (hY : ∀ᶠ T in atTop,
      Y (2*T) = compactStripShift (-breakingCenter d T) (splice C u.map v.map T)) :
    let N := in_model (g := g) C (hFlow 1 ⟨zero_le_one,le_rfl⟩)
    flowSmall W d N hω := by
  intro N ε hε
  have hm := end_middle_small incl hRate hF hG C u v hω hFlow ε hε
  filter_upwards [hm,eventually_double W,hY] with T ht hL hshift
  let c : Point := (-breakingCenter d T,0)
  have hc (z : Point) : (z+c).2 = z.2 := add_zero _
  intro z hz
  have hw : |(z+c).1| < 7*T/16 := by
    change |z.1 + -breakingCenter d T| < 7*T/16
    rw [← sub_eq_add_neg]
    exact hz.1
  have hs : z+c ∈ S₀ := by
    change (z+c).2 ∈ Icc (0:ℝ) 1
    rw [hc]
    exact hz.2
  have h := ht (z+c) hs hw
  let S := atDouble W T
  let m := stripMap (splice C u.map v.map T)
  let f := N.read m
  have hy (q : Point) : S.tube.tube (q,0) = m (q+c) := by
    rw [← MiddleChart.centre_value,S.centre_map,hL,hshift,stripMap_compactStripShift]
    unfold m
    rw [← hc q]
    rfl
  have he (q : Point) (hq : q ∈ S₀) :
      N.coordinates hND S.tube (q,0) = f (q+c) := by
    rw [MiddleChart.undone _ _ _ hq,hy]
    unfold f MiddleChart.read
    rw [hc]
  refine ⟨?_,?_,?_⟩
  · rw [hy,← hc z]
    exact h.1
  · rw [he z hz.2]
    exact h.2.1
  intro ho
  have hf : (fun q ↦ N.coordinates hND S.tube (q,0)) =ᶠ[𝓝 z] fun q ↦ f (q+c) :=
    by filter_upwards [stripClosed_mem_nhds ho] with q hq; exact he q hq
  rw [chartBaseFDeriv,hf.fderiv_eq,fderiv_comp_add_right]
  apply h.2.2
  rw [hc]
  exact ho

theorem fixed_negative_flow
    (C : ChordFlowCoordinates P₀ L₀ L₁ x₀.val V)
    (w : ContinuationStrip D lower upper input x₀.val) (u : Strip P₀ x₀ y₀)
    {r : ℝ} (h : NegativeBreakingPreglueAt C w u r) :
    ∀ᶠ T in atTop, negativeBreakingPreglue C w u (2*T) =
      compactStripShift (-breakingCenter false T) (splice C u.map w.map T) := by
  have hg := eventually_good C u.map w.map u.smooth w.smooth u.atInput w.atOutput
  filter_upwards [hg,eventually_ge_atTop (r/2)] with T ht hT
  have he : 2*T/2 = T := by ring
  have hh := negative_shift C w u (h.at_length (2*T) (by linarith)) (by rw [he]; exact ht)
  simpa only [he,breakingCenter,breakingShift,Bool.false_eq_true,ite_false,neg_neg] using hh

theorem fixed_positive_flow
    (C : ChordFlowCoordinates P₀ L₀ L₁ x₀.val V)
    (w : ContinuationStrip D lower upper x₀.val output) (u : Strip P₀ y₀ x₀)
    {r : ℝ} (h : PositiveBreakingPreglueAt C w u r) :
    ∀ᶠ T in atTop, positiveBreakingPreglue C w u (2*T) =
      compactStripShift (-breakingCenter true T) (splice C w.map u.map T) := by
  have hg := eventually_good C w.map u.map w.smooth u.smooth w.atInput u.atOutput
  filter_upwards [hg,eventually_ge_atTop (r/2)] with T ht hT
  have he : 2*T/2 = T := by ring
  have hh := positive_shift C w u (h.at_length (2*T) (by linarith)) (by rw [he]; exact ht)
  simpa only [he,breakingCenter,breakingShift,ite_true,neg_neg] using hh


end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
