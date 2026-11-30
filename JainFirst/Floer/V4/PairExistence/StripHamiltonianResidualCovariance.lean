module

public import JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-!
# Exact Hamiltonian flow covariance of the strip equation

The time-zero-to-time-t flow transports the two derivatives at any smooth
map germ. In the transverse derivative its time contribution is exactly the
Hamiltonian term. This comparison applies to displaced maps in a strip tube.
-/

public noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (A : StripData form) (hform : form.IsNondegenerate)

local notation "Point" => (ℝ × ℝ)
local notation "Is" => 𝓘(ℝ, Point)

include hform

/-- Forward flow sends the longitudinal derivative to the ordinary derivative,
and the transverse derivative to the exact covariant derivative. -/
theorem chordFlow_forward_derivatives_of_germ {v : Point → M} {z : Point}
    (hv : MDifferentiableAt Is I v z) :
    let w := fun q : Point ↦ chordFlow A 0 q.2 (v q)
    let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform (v z) z.2
    e (mfderiv Is I v z (1, 0)) = mfderiv Is I w z (1, 0) ∧
      e (mfderiv Is I v z (0, 1)) =
        Sub.sub (α := E) (mfderiv Is I w z (0, 1)) (chordVectorField A z.2 (w z)) := by
  let w := fun q : Point ↦ chordFlow A 0 q.2 (v q)
  let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform (v z) z.2
  let X : E := chordVectorField A z.2 (w z)
  have hτ : HasMFDerivAt Is 𝓘(ℝ) Prod.snd z (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp (chordVectorField_complete A hform)
    ((chordVectorField_smooth A hform).of_le (by simp)) hτ hv.hasMFDerivAt 0).mfderiv
  have h (a : Point) :
      (mfderiv Is I w z a : E) = e (mfderiv Is I v z a) + a.2 • X := by
    have he : e (mfderiv Is I v z a) = mfderiv I I (chordFlow A 0 z.2) (v z) (mfderiv Is I v z a) :=
      chordFlowTangentTransport_apply A hform (v z) z.2 (mfderiv Is I v z a)
    exact (DFunLike.congr_fun hD a).trans (congrArg (fun q : E ↦ q + a.2 • X) he.symm)
  refine ⟨?_, ?_⟩
  · simpa only [zero_smul, add_zero] using (h (1, 0)).symm
  · change e (mfderiv Is I v z (0, 1)) = Sub.sub (α := E) (mfderiv Is I w z (0, 1)) X
    rw [h (0, 1), one_smul]
    exact (add_sub_cancel_right (e (mfderiv Is I v z (0, 1))) X).symm

/-- The exact residual covariance, without assuming that either map is a
solution. The pulled principal term can still depend on time. -/
theorem chordFlow_forward_residual_of_germ {v : Point → M} {z : Point}
    (hv : MDifferentiableAt Is I v z) :
    let w := fun q : Point ↦ chordFlow A 0 q.2 (v q)
    let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform (v z) z.2
    let J : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, w z)
    e (Add.add (α := E) (mfderiv Is I v z (1, 0))
      (chordFlowPulledStructure A hform (v z) z.2 (mfderiv Is I v z (0, 1)))) =
      Add.add (α := E) (mfderiv Is I w z (1, 0))
        (J (Sub.sub (α := E) (mfderiv Is I w z (0, 1)) (chordVectorField A z.2 (w z)))) := by
  let w := fun q : Point ↦ chordFlow A 0 q.2 (v q)
  let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform (v z) z.2
  let J : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, w z)
  let vₛ : E := mfderiv Is I v z (1, 0)
  let vₜ : E := mfderiv Is I v z (0, 1)
  obtain ⟨h₁, h₂⟩ := chordFlow_forward_derivatives_of_germ A hform hv
  change e (vₛ + e.symm (J (e vₜ))) = _
  rw [map_add, e.apply_symm_apply, h₁, h₂]
  rfl

end JainFirst.Floer.V4
