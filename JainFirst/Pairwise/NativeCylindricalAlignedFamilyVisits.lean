module

public import JainFirst.Pairwise.NativeCylindricalAlignedReadback
public import JainFirst.Pairwise.NativeCylindricalAdmissibleVisits

/-!
# Supported regular visits for the aligned cylindrical family

The buffered trace window is fixed before the end bundle and before any
Hilbert parameter or strip. Every cross-incoming strip of the constructed
family has an open patch of regular injective points where its actual
retained perturbation dictionary is active.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped Topology ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAlignedAdmissible

open Analysis Floer Floer.V4 GraphTrace NativeCylindricalAdmissible
open NativeCylindricalOriginalEnds (AlignedEndReferences)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  (B : AlignedEndReferences E) (s : Finset E) (a : Dart E → Vec3)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge

/-- A family chosen on the initially buffered window has active regular
visits for all cross-incoming strips of all its parameters. The original
height, trace, stage and supplied aligned references remain fixed. -/
theorem exists_actualFamily_with_regular_visits :
    ∃ F : ActualFamily (bufferedWindow W) edge B s a,
      ∀ (b : HilbertParameters)
        (P' : Set ((UnitSphere × UnitSphere) × (RD → UnitSphere)))
        (rest : Set (RD → UnitSphere))
        (input output : HamiltonianChord (F.data b)
          (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
          (cobordismFixedBoundaryUpper hR rest))
        (u : Strip (F.data b) input output),
      (((input.val chordStart).1.1.im = 0 ∧
          (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
        ((output.val chordStart).1.1.im = 0 ∧
          (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)) →
      ∃ G : Set (ℝ × ℝ), IsOpen G ∧ G.Nonempty ∧
        ∀ z ∈ G, z ∈ openStrip ∧
          F.cutoff (z.2, cobordismFixedBoundary_fullAmbientInclusion RD (stripMap u.map z)) ≠ 0 ∧
          (z.2, cobordismFixedBoundary_fullAmbientInclusion RD (stripMap u.map z)) ∈
            interior (F.support : Set (ℝ × Ambient RD)) ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ) (Model RD) (stripMap u.map) z (0, 1) ≠ 0 ∧
          (𝓝 (z.2, stripMap u.map z)).comap (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  obtain ⟨F⟩ := exists_actualFamily (bufferedWindow W) edge B s a
  refine ⟨F, fun b P' rest input output u hEnds ↦ ?_⟩
  exact Family.crossIncoming_regular_cutoff_visit W F
    (fun _ _ ↦ rfl) b (bufferedWindow W).incomingProfile P' rest u hEnds

end JainFirst.Pairwise.NativeCylindricalAlignedAdmissible
