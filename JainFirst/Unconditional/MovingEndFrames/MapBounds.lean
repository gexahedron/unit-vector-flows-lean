module

public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice
public import JainFirst.Validation.CompositionActualHeldNativeRows
public import JainFirst.Unconditional.MovingEndFrames.Shifts
import JainFirst.StripLevelsCuts

/-! Return uniform compactness, first derivatives and overlap convergence to the original strip coordinates. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology Metric
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift_start lengthShift_finish)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
set_option Elab.async false
set_option maxRecDepth 4096

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip


variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}


theorem shifted_strip_derivative {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (i : M → A) (v : C(Square, M)) (a : ℝ) (z : Point) :
    fderivWithin ℝ (fun w ↦ i (stripMap (compactStripShift a v) w)) S₀ z =
      fderivWithin ℝ (fun w ↦ i (stripMap v w)) S₀ (a+z.1,z.2) := by
  have he : (fun w ↦ i (stripMap (compactStripShift a v) w)) =
      (fun w : Point ↦ i (stripMap v (a+w.1,w.2))) := by
    funext w
    rw [stripMap_compactStripShift,add_comm]
  have hs : S₀ = (univ : Set ℝ) ×ˢ Icc (0:ℝ) 1 := by
    ext z
    exact ⟨fun h ↦ ⟨mem_univ _,h⟩,fun h ↦ h.2⟩
  rw [he,hs]
  exact JainFirst.StripCompactness.fderivWithin_strip_translate
    (u := fun w ↦ i (stripMap v w)) a z

theorem end_map_bounds [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ V] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    {γ : C(ChordInterval,M)} {C : ChordFlowCoordinates P L₀ L₁ γ V}
    {a b : C(Square,M)} (f : ℝ → ℝ) (U : ℝ → C(Square,M))
    (hY : HeldCut C a b (fun t ↦ compactStripShift (f t) (U (2*t))))
    (hea : ∀ t, a (chordFinish,t) = γ chordStart)
    (heb : ∀ t, b (chordStart,t) = γ chordStart)
    (ha : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap b) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ i (stripMap a w)) S₀ z‖ ≤ Ba)
    (hBb : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ i (stripMap b w)) S₀ z‖ ≤ Bb) :
    (∃ K : Set M, IsCompact K ∧ ∀ᶠ R in atTop, ∀ q, U R q ∈ K) ∧
    (∃ B : ℝ, ∀ᶠ R in atTop, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ i (stripMap (U R) w)) S₀ z‖ ≤ B) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ z ∈ S₀, |z.1 - f (R/2)| ≤ 1 →
      dist (stripMap (U R) z) (γ chordStart) ≤ η := by
  let Y := fun t ↦ compactStripShift (f t) (U (2*t))
  have undo (R : ℝ) : U R = compactStripShift (-f (R/2)) (Y (R/2)) := by
    unfold Y
    rw [← compactStripShift_add,neg_add_cancel,compactStripShift_zero,show 2*(R/2) = R by ring]
  have hdiv : Tendsto (fun R : ℝ ↦ R/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  obtain ⟨K,hK,_,_,hp⟩ := held_compact hY hea heb
  obtain ⟨B,hB⟩ := held_jet i hY hea heb ha hb hBa hBb
  refine ⟨⟨K,hK,?_⟩,⟨B,?_⟩,?_⟩
  · filter_upwards [hdiv.eventually hp] with R hR q
    rw [undo R,compactStripShift_apply]
    exact hR _
  · filter_upwards [hdiv.eventually hB] with R hR z hz
    rw [undo R,shifted_strip_derivative]
    exact hR _ hz
  · intro η hη
    filter_upwards [hdiv.eventually (held_neck_close hY hea heb η hη)] with R hR z hz hsmall
    rw [undo R,stripMap_compactStripShift]
    exact hR _ hz (by simpa only [sub_eq_add_neg] using hsmall)

end JainFirst.Unconditional.ContinuationBreakingFrames
