module

public import JainFirst.Pairwise.TrineSpatialGluingTraceProjection
public import JainFirst.Pairwise.TrineSpatialGluingParameterBackground

/-!
# Supremum-norm continuity of the translated actual trace projections

The genuine compact boundary projection is extended constantly in the
transverse variable. Its longitudinal translates are bounded operator
fields, continuous in the neck parameter in the supremum norm. Their
ranges are exactly the translated native boundary planes.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))

/-- Extend the actual boundary projection constantly across the compact
transverse interval. -/
def trineSpatialGluingTraceProjectionSquare (j : Bool) :
    C(Square, Fibre →L[ℝ] Fibre) :=
  (trineSpatialGluingTraceProjection u T j).comp ⟨Prod.fst, continuous_fst⟩

/-- The literal translated actual boundary projector, as a bounded field
on the full real coordinate plane. -/
def trineSpatialGluingTraceProjectionTranslated (j : Bool) (a : ℝ) :
    Point →ᵇ (Fibre →L[ℝ] Fibre) :=
  spatialGluingParameterTranslated (trineSpatialGluingTraceProjectionSquare u T j) a

theorem trineSpatialGluingTraceProjectionTranslated_apply (j : Bool) (a : ℝ) (z : Point) :
    trineSpatialGluingTraceProjectionTranslated u T j a z =
      trineSpatialGluingTraceProjection u T j (stripParameter (z.1 + a)) := by
  change compactStripShift a (trineSpatialGluingTraceProjectionSquare u T j)
    (stripParameter z.1, chordParameter z.2) = _
  exact compactStripShift_finite a (trineSpatialGluingTraceProjectionSquare u T j) z.1
    (chordParameter z.2)

/-- Actual trace projections vary continuously with the neck length in
the supremum norm over the entire strip. -/
theorem continuous_trineSpatialGluingTraceProjectionTranslated (j : Bool) :
    Continuous (trineSpatialGluingTraceProjectionTranslated u T j) :=
  continuous_spatialGluingParameterTranslated.comp (continuous_id.prodMk continuous_const)

theorem trineSpatialGluingTraceProjectionTranslated_range (j : Bool) (a : ℝ) (z : Point) :
    (trineSpatialGluingTraceProjectionTranslated u T j a z).range =
      trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (z.1 + a) := by
  rw [trineSpatialGluingTraceProjectionTranslated_apply]
  exact trineSpatialGluingTraceProjection_range u T j (z.1 + a)

theorem trineSpatialGluingTraceProjectionTranslated_eq_self_iff
    (j : Bool) (a : ℝ) (z : Point) (v : Fibre) :
    trineSpatialGluingTraceProjectionTranslated u T j a z v = v ↔
      v ∈ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (z.1 + a) := by
  rw [← trineSpatialGluingTraceProjectionTranslated_range u T j a z]
  constructor
  · intro h
    exact ⟨v, h⟩
  · rintro ⟨w, rfl⟩
    rw [trineSpatialGluingTraceProjectionTranslated_apply]
    exact congrArg (fun A : Fibre →L[ℝ] Fibre ↦ A w)
      (trineSpatialGluingTraceProjection_idempotent u T j (stripParameter (z.1 + a)))

theorem trineSpatialGluingTraceProjectionTranslated_idempotent (j : Bool) (a : ℝ) (z : Point) :
    (trineSpatialGluingTraceProjectionTranslated u T j a z).comp
        (trineSpatialGluingTraceProjectionTranslated u T j a z) =
      trineSpatialGluingTraceProjectionTranslated u T j a z := by
  rw [trineSpatialGluingTraceProjectionTranslated_apply]
  exact trineSpatialGluingTraceProjection_idempotent u T j (stripParameter (z.1 + a))

end JainFirst.Pairwise.TrineAmbient
