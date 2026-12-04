module

public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets

/-!
# Neck continuity of the complete actual trace-projection first jet

The derivative compactification gives a bounded continuous family of
the literal value and longitudinal derivative after translation. Both
slots vary continuously in the supremum norm over the full strip.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Fibre" => TrineArcFibre
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- The complete first jet of each actual boundary projection admits a
bounded realization whose dependence on translation is continuous in
the supremum norm. The two slots are the literal native projection and
its true longitudinal derivative. -/
theorem exists_trineSpatialGluingTraceProjectionJetTranslated
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (j : Bool) :
    ∃ J : ℝ → Point →ᵇ (Endo × Endo), Continuous J ∧
      ∀ (b : ℝ) (z : Point), J b z =
        (trineSpatialGluingTraceProjection u T j (stripParameter (z.1 + b)),
          deriv (fun s : ℝ ↦ trineSpatialGluingTraceProjection u T j (stripParameter s))
            (z.1 + b)) := by
  obtain ⟨K, hK, _, _⟩ := exists_trineSpatialGluingTraceProjectionDerivCompactification
    u T hCert hγ hDecay a ha j
  let F : C(Square, Endo × Endo) :=
    (trineSpatialGluingTraceProjectionSquare u T j).prodMk K
  refine ⟨spatialGluingParameterTranslated F,
    continuous_spatialGluingParameterTranslated.comp (continuous_id.prodMk continuous_const), ?_⟩
  intro b z
  change compactStripShift b F (stripParameter z.1, chordParameter z.2) = _
  rw [compactStripShift_finite]
  change (trineSpatialGluingTraceProjection u T j (stripParameter (z.1 + b)),
    K (stripParameter (z.1 + b), chordParameter z.2)) = _
  rw [hK]

end JainFirst.Pairwise.TrineAmbient
