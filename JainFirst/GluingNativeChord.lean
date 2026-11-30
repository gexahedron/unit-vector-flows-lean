module

public import JainFirst.GluingNativeResidual
public import JainFirst.GluingSpliceTubes
public import JainFirst.StripGluingChord
import all JainFirst.GluingSpliceTubes
import all JainFirst.StripGluingEquation

/-!
# The native equation in package A's chord tube

The actual manifold-valued tube of `GluingSpliceTubes` solves the native Floer
equation exactly when its displacement solves the shifted coordinate equation of
GLU4. The time derivative of the coordinate chord is retained in the lower order
term. This wires the constructed tube to the residual/frame transport theorem.
-/

public noncomputable section

open Function Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The genuine chord tube has precisely the shifted strip equation, including the
time derivative of the moving chord and the actual Hamiltonian vector fields. -/
theorem nativeResidual_chordTube_zero_iff
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    {a : ℝ → V} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z.2) (hξ : DifferentiableAt ℝ ξ z)
    (htarget : a z.2 + ξ z ∈ ψ.target) :
    nativeResidual form J Ks Kt
        (fun q ↦ chordTubeMap ψ.toOpenPartialHomeomorph a (q.2, ξ q)) z = 0 ↔
      coordinateOperator (chordShiftA (nativeChartA ψ J) a)
        (chordShiftG (nativeChartA ψ J) (nativeChartG ψ J form Ks Kt) a) ξ z = 0 := by
  let f : ℝ × ℝ → V := fun q ↦ a q.2 + ξ q
  let u : ℝ × ℝ → M := ψ.symm ∘ f
  have hf : DifferentiableAt ℝ f z :=
    (ha.hasDerivAt.hasFDerivAt_comp_snd.add hξ.hasFDerivAt).differentiableAt
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    (ψ.symm.mdifferentiableAt (by simp) htarget).comp z
      (mdifferentiableAt_iff_differentiableAt.mpr hf)
  have hsource : u z ∈ ψ.source := ψ.map_target htarget
  have heq : (ψ ∘ u) =ᶠ[𝓝 z] f := by
    filter_upwards [hf.continuousAt.eventually (ψ.open_target.mem_nhds htarget)] with q hq
    exact ψ.right_inv hq
  have h := (coordinateOperator_nativeChart_zero_iff ψ J form Ks Kt hu hsource).symm
  have h' : nativeResidual form J Ks Kt u z = 0 ↔
      coordinateOperator (nativeChartA ψ J) (nativeChartG ψ J form Ks Kt) f z = 0 := by
    simpa only [coordinateOperator, heq.fderiv_eq, heq.eq_of_nhds] using h
  change nativeResidual form J Ks Kt u z = 0 ↔ _
  rw [← coordinateOperator_chord_add (nativeChartA ψ J)
    (nativeChartG ψ J form Ks Kt) ha hξ]
  exact h'

end JainFirst.StripGluing
