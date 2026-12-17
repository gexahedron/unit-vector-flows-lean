module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Radial
public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.StripClassCore

/-! The native radial square keeps its original physical traces at every
compactified source point, then reads them in the installed coefficient
labels. The two complete asymptotic chord paths are fixed, not just their
boundary corners. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local instance regionalSignedClassFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)

local notation "X" => StripW1p δ planes 4
local notation "Square" => ChordInterval × ChordInterval

/-- Read the two original native maps in their given labels. The agreement is
an equality of signed integral classes, before evaluation of a character. -/
theorem signedSquareClass_eq_of_regional_native_readout
    {lo hi : ChordInterval → Set M} {low high : Set M}
    (hLo : ∀ s, lo s ⊆ low) (hHi : ∀ s, hi s ⊆ high)
    {input output : C(ChordInterval,M)}
    (hEnds : ∀ x t, S.map x (chordStart,t) = output t ∧ S.map x (chordFinish,t) = input t)
    (hSides : ∀ x ∈ S.region, ∀ s,
      S.map x (s,chordStart) ∈ lo s ∧ S.map x (s,chordFinish) ∈ hi s)
    {u v : C(Square,M)} {x : X} (hx : x ∈ S.region)
    (hU : S.map 0 = u) (hV : S.map x = v)
    (hu₀ : ∀ s, u (s,0) ∈ low) (hu₁ : ∀ s, u (s,1) ∈ high)
    (hv₀ : ∀ s, v (s,0) ∈ low) (hv₁ : ∀ s, v (s,1) ∈ high) :
    signedSquareClass (stripLabels low high) false true u hu₀ hu₁ =
      signedSquareClass (stripLabels low high) false true v hv₀ hv₁ := by
  obtain ⟨Q,hQ⟩ := exists_radial_native_homotopy S hx
  let P : u.Homotopy v := Q.cast hU hV
  have hPhysical (r s t : ChordInterval) :
      P (r,(s,t)) = S.map ((r : ℝ) • x) (s,t) :=
    hQ r (s,t)
  refine signedSquareClass_eq_of_fixed_end_homotopy (stripLabels low high) false true
    u v hu₀ hu₁ hv₀ hv₁ P output input (fun r s ↦ ?_) (fun r s ↦ ?_)
    (fun r t ↦ ?_) (fun r t ↦ ?_)
  · rw [hPhysical]
    exact hLo s (hSides _ (radial_mem_region S hx r) s).1
  · rw [hPhysical]
    exact hHi s (hSides _ (radial_mem_region S hx r) s).2
  · rw [hPhysical]
    exact (hEnds _ t).1
  · rw [hPhysical]
    exact (hEnds _ t).2

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.signedSquareClass_eq_of_regional_native_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.signedSquareClass_eq_of_regional_native_readout
