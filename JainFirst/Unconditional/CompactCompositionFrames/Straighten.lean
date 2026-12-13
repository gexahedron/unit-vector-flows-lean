module

public import JainFirst.Unconditional.CompactCompositionError.RoundTrip
public import JainFirst.Validation.CompositionActualHeldNativeRows
import all TauCeti.Geometry.Symplectic.Floer.Pregluing
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.CompactStripShift

/-! The chord-flow preglue becomes the same compactified chart splice after straightening, including the two end faces. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames


open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
local notation "S₀" => JainFirst.Floer.closedStrip

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (a b : C(Square, M))

theorem straightened_smooth (m : C(Square, M))
    (hm : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap m) S₀) :
    ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (C.straightC m)) S₀ :=
  ((C.straight_smooth m hm).mono (fun _ hz ↦ ⟨mem_univ _,hz⟩)).congr
    (fun _ hz ↦ C.stripMap_straightC m hz)

theorem straightened_jet (m : C(Square,M))
    (i : M → A) {z : Point} (hz : z ∈ S₀) :
    fderivWithin ℝ (fun w ↦ i (stripMap (C.straightC m) w)) S₀ z =
      fderivWithin ℝ (fun w ↦ i (C.straight m w)) S₀ z :=
  fderivWithin_congr (fun _ hw ↦ congrArg i (C.stripMap_straightC m hw))
    (congrArg i (C.stripMap_straightC m hz))

theorem straightened_cut
    (ha : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap b) S₀)
    (he : ∀ t, a (chordFinish,t) = γ t) (hf : ∀ t, b (chordStart,t) = γ t) :
    HeldCut C (C.straightC a) (C.straightC b) (fun T ↦ C.straightC (splice C a b T)) := by
  unfold HeldCut
  filter_upwards [eventually_good C a b ha hb he hf] with T ht
  intro p
  have hh : splice C a b T p = raw C a b T p := by
    simp only [splice, dite_eq_left ht.continuous]
    rfl
  change C.back (p.2 : ℝ) (splice C a b T p) = _
  rw [hh]
  unfold raw compactifyStrip
  split_ifs with h h'
  · let z : Point := (JainFirst.Floer.V4.finiteStripParameter p.1,(p.2 : ℝ))
    have ha' : z + (T,0) ∈ S₀ := by
      change (p.2 : ℝ) + 0 ∈ Width
      rw [add_zero]
      exact p.2.property
    have hb' : z - (T,0) ∈ S₀ := by
      change (p.2 : ℝ) - 0 ∈ Width
      rw [sub_zero]
      exact p.2.property
    change C.back z.2 (formula C a b T z) = JainFirst.StripGluing.chartPreglue
      C.chart.toOpenPartialHomeomorph (stripMap (C.straightC a)) (stripMap (C.straightC b)) T z
    rw [formula,C.back_flow]
    simp only [JainFirst.StripGluing.chartPreglue,TauCeti.Floer.preglue,Function.comp_apply,
      C.stripMap_straightC a ha',C.stripMap_straightC b hb']
  · rfl
  · rfl

end JainFirst.Unconditional.CompactCompositionFrames
