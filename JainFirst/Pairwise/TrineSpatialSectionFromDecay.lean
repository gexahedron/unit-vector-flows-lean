module

public import JainFirst.Pairwise.TrineSpatialSection
public import JainFirst.Pairwise.TrineSpatialSectionBackground
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Pairwise.TrineProductReindex

/-!
# Actual completed trine strip sections from verified end decay

The same original-frame certified transport is used for the nonlinear
section, the exact finite background, and its uniform end estimates.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)
local notation "K" => trineSpatialIndexedMap u.map

/-- A fixed actual strip with constant chords and established native decay has
a full native Sobolev-section realization for each positive weight. Its
transport, first jet, mapping centre, and all displaced equations are literal. -/
theorem exists_trineSpatial_fullSection_of_decay
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct) (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : StripProductTransport K,
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix) ∧
      ∃ b : Point →ᵇ TrineSpatialJetFeatures,
        (∀ w ∈ Floer.closedStrip, b w = trineSpatialResidualJetAt u.map T w) ∧
        TrineSpatialSectionOn u T δ b := by
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified K
    (contMDiff_toPi.comp_contMDiffOn u.smooth)
  obtain ⟨b, hb, hCompact⟩ := exists_trineSpatialJetBackground u T hCert hγ hDecay a ha
  exact ⟨T, hCert, b, hb, exists_trineSpatial_spatialSectionChart_of_jetBackground u T δ hδ b hb hCompact⟩

end JainFirst.Pairwise.TrineAmbient
