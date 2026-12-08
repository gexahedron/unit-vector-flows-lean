module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
public import JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import Mathlib.Topology.ContinuousMap.Compact

/-! Transfer radial invariance to an open neighbourhood in the original
compact-open topology, not merely to small Banach-coordinate states. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance nativeNeighborhoodFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ planes)

local notation "X" => StripW1p δ planes 4
local notation "Square" => ChordInterval × ChordInterval

/-- A branch of the full native compact-open neighbourhood has the same
original signed class whenever its coefficient traces are read in the
same fixed labels.  This applies to every original confined solution
of the selected equation with precisely the same two full chords. -/
theorem exists_fixedFullChord_native_signedClass_neighborhood
    {lo hi : ChordInterval → Set M} {low high K : Set M}
    (hLo : ∀ s, lo s ⊆ low) (hHi : ∀ s, hi s ⊆ high)
    {input output : C(ChordInterval,M)}
    (u : ContinuationStrip D lo hi input output) (ι : C(M,A))
    (hU : S.map 0 = u.map)
    (hEnds : ∀ x t, S.map x (chordStart,t) = output t ∧ S.map x (chordFinish,t) = input t)
    (hSides : ∀ x ∈ S.region, ∀ s,
      S.map x (s,chordStart) ∈ lo s ∧ S.map x (s,chordFinish) ∈ hi s)
    {η : ℝ} (hη : 0 < η)
    (hRecover : ∀ v : ContinuationStrip D lo hi input output, range v.map ⊆ K →
      (∀ z ∈ closedStrip, ‖ι (stripMap v.map z) - ι (stripMap u.map z)‖ ≤ η) →
      ∃ x ∈ S.region, S.map x = v.map) :
    ∃ O : Set C(Square,M), IsOpen O ∧ u.map ∈ O ∧
      ∀ v : ContinuationStrip D lo hi input output, range v.map ⊆ K → v.map ∈ O →
        signedSquareClass (stripLabels low high) false true u.map
            (fun s ↦ hLo s (u.atLower s)) (fun s ↦ hHi s (u.atUpper s)) =
          signedSquareClass (stripLabels low high) false true v.map
            (fun s ↦ hLo s (v.atLower s)) (fun s ↦ hHi s (v.atUpper s)) := by
  let post : C(Square,M) → C(Square,A) := ContinuousMap.comp ι
  let O : Set C(Square,M) := post ⁻¹' ball (post u.map) η
  have hO : IsOpen O := isOpen_ball.preimage (ContinuousMap.continuous_postcomp ι)
  have hu : u.map ∈ O := mem_ball_self hη
  refine ⟨O,hO,hu,fun v hvK hv ↦ ?_⟩
  have hv' : dist (post v.map) (post u.map) < η := hv
  have hcl (z : ℝ × ℝ) (_ : z ∈ closedStrip) :
      ‖ι (stripMap v.map z) - ι (stripMap u.map z)‖ ≤ η := by
    have ht := (ContinuousMap.dist_apply_le_dist (f := post v.map) (g := post u.map)
      (stripParameter z.1,chordParameter z.2)).trans hv'.le
    simpa only [post, ContinuousMap.comp_apply, dist_eq_norm, stripMap] using ht
  obtain ⟨x,hx,hV⟩ := hRecover v hvK hcl
  exact signedSquareClass_eq_of_regional_native_readout S hLo hHi hEnds hSides hx hU hV _ _ _ _

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_fixedFullChord_native_signedClass_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_fixedFullChord_native_signedClass_neighborhood
