module

public import JainFirst.Pairwise.NativeCylindricalTestConfiguration
public import JainFirst.Unconditional.CrossBlock.MatchedChain

/-!
# Cross-block exterior chords on the fixed cylinder

Blueprint action `cross-block-bubbles--nonstationary-residual-level`, in its form on the fixed cylindrical ambient.

The two incoming end fibres of the selected test configuration lie over the two literal crossing points
`W.torusCrossing` and `W.antidiagonalCrossing` of one `NativeCylindricalTestWindow`, which are distinct
(`incoming_crossing_order`). `CrossIncomingEnds W input output` says that the two exterior chords start over these
two points, in either order. It names the constructed crossing points; no inequality of chords is supplied.

* `CrossIncomingEnds.ne`: such exterior chords are distinct.
* **`MatchedChain.exists_nonstationary_of_crossIncoming`**: a matched chain joining them has a nonstationary level.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace

set_option autoImplicit false

local notation "Pair" => (UnitSphere × UnitSphere)

variable {F K N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {IN : ModelWithCorners ℝ F K}
  [MetricSpace N] [ChartedSpace K N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm
    (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) IN)
    (CobordismFixedBoundaryAmbient N)}
  {A : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient N)}
  {R : ℝ} {hR : 0 < R}

/-- The two exterior chords of a cross-block entry start over the two literal incoming crossing points of the
window `W`, in either order. -/
def CrossIncomingEnds (W : NativeCylindricalTestWindow hR) (input output : HamiltonianChord A L₀ L₁) : Prop :=
  ((input.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile W.torusCrossing ∧
      (output.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing) ∨
    ((input.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing ∧
      (output.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile W.torusCrossing)

/-- The two literal incoming crossing points are distinct points of the plane. -/
theorem incoming_crossing_points_ne (W : NativeCylindricalTestWindow hR) :
    cobordismFixedPlanarParam W.incomingProfile W.torusCrossing ≠
      cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing := by
  intro h
  have hx := congrArg Complex.re h
  change W.torusCrossing = W.antidiagonalCrossing at hx
  exact (ne_of_lt W.incoming_crossing_order) hx.symm

/-- Exterior chords over the two distinct incoming crossings are distinct chords. -/
theorem CrossIncomingEnds.ne {W : NativeCylindricalTestWindow hR} {input output : HamiltonianChord A L₀ L₁}
    (h : CrossIncomingEnds W input output) : input ≠ output := by
  intro hEq
  have hp := congrArg (fun c : HamiltonianChord A L₀ L₁ ↦ (c.val chordStart).1.1) hEq
  rcases h with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · exact incoming_crossing_points_ne W (hi.symm.trans (hp.trans ho))
  · exact incoming_crossing_points_ne W (ho.symm.trans (hp.symm.trans hi))

/-- **Cross-block ends force a nonstationary residual level.** A matched chain of actual native strips whose
exterior chords start over the two literal incoming crossings has a nonstationary level. All levels, chords and
supports are the given ones; stationary levels are allowed. -/
theorem MatchedChain.exists_nonstationary_of_crossIncoming {W : NativeCylindricalTestWindow hR}
    {input output : HamiltonianChord A L₀ L₁} (c : MatchedChain A L₀ L₁ input output)
    (h : CrossIncomingEnds W input output) : ∃ i, (c.level i).Nonstationary :=
  c.exists_nonstationary h.ne

end JainFirst.Unconditional.CrossBlock
