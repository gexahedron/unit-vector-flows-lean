module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.MixedFilterReadback
public import JainFirst.NativeStripShiftMass
import all JainFirst.StripBubble3Boundary

/-! A genuinely moving original boundary centre can be retained exactly
by translating the same strip. The inserted scale and orientation do not
change, even when centre drift is larger than the bubble scale. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem boundaryAffine_add_longitudinal (upper : Bool) (s a ε : ℝ) (z : ℂ) :
    boundaryAffine upper s ε z + (a : ℂ) = boundaryAffine upper (s + a) ε z := by
  cases upper <;> simp only [boundaryAffine, Bool.false_eq_true, ite_false, ite_true,
    Complex.ofReal_add] <;> ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem nativeRescaledReadback_after_actualRecenter
    (u : ℕ → Strip D x x) (upper : Bool) (s : ℝ) (c ε : ℕ → ℝ)
    {v : ℂ → M}
    (hv : ContinuousOn v upperHalfPlane)
    (hActual : ∀ z ∈ upperHalfPlane,
      Tendsto (fun p : ℕ × ℂ ↦ (u p.1).complexMap (boundaryAffine upper (c p.1) (ε p.1) p.2))
        (atTop ×ˢ 𝓝[upperHalfPlane] z) (𝓝 (v z))) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ ((u n).longitudinalShift (c n - s)).complexMap
        (boundaryAffine upper s (ε n) z)) v atTop upperHalfPlane := by
  apply locallyUniformOn_of_native_mixedFilter hv
  intro z hz
  have heq (p : ℕ × ℂ) :
      ((u p.1).longitudinalShift (c p.1 - s)).complexMap
        (boundaryAffine upper s (ε p.1) p.2) =
      (u p.1).complexMap (boundaryAffine upper (c p.1) (ε p.1) p.2) := by
    rw [Strip.longitudinalShift_complexMap,boundaryAffine_add_longitudinal,
      show s + (c p.1 - s) = c p.1 by ring]
  exact (hActual z hz).congr (fun p ↦ (heq p).symm)

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.boundaryAffine_add_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.boundaryAffine_add_longitudinal

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeRescaledReadback_after_actualRecenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeRescaledReadback_after_actualRecenter
