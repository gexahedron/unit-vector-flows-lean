module

public import JainFirst.Pairwise.TrineSpatialSectionFromDecay
public import JainFirst.Pairwise.TrineSpatialSectionRoundReduction
public import JainFirst.Pairwise.TrineHeightDecay

/-!
# Actual full sections for the direct first-sphere height pair

The four literal height chords supply the two constant faces, and the
direct locally-round height theorem supplies native all-orders decay.
The nonlinear weighted section, its derivative and its genuine smooth
round normalization require no balanced-to-height interpolation.
-/

public noncomputable section

open Filter Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)

/-- Any actual strip for the prescribed locally-round height datum has the
genuine full weighted nonlinear section. The canonical principal readout
is smooth and constant on both full-width tails. -/
theorem exists_trineHeight_originalFullSection
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hround : ∀ k : Bool × Bool,
      ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint k.1 k.2 ∈ U ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) v = triangleProductStructure p v)
    (x y : HamiltonianChord D globalTrine globalEquators) (u : Strip D x y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i)
        (T.coords i).matrix) ∧
      ∃ b : Point →ᵇ TrineSpatialJetFeatures,
        (∀ w ∈ Floer.closedStrip, b w = trineSpatialResidualJetAt u.map T w) ∧
        TrineSpatialSectionOn u T δ b ∧
        ContDiffOn ℝ ∞ (fun w : Point ↦
          (trineSpatialCanonicalRoundReadout u T (stripParameter w.1, chordParameter w.2)).toContinuousLinearMap)
          Floer.closedStrip ∧
        ∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1,
          trineSpatialCanonicalRoundReadout u T (stripParameter s, chordParameter t) =
            trineSpatialCanonicalRoundReadout u T (side out, stripTransportMidpoint) := by
  obtain ⟨γ, hγ, hγu⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  obtain ⟨o₀, i₀, hx⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ x
  obtain ⟨o₁, i₁, hy⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ y
  let k (out : Bool) := if out then (o₁, i₁) else (o₀, i₀)
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha (out : Bool) (t : ChordInterval) : (if out then y else x).val t = a out := by
    cases out
    · exact hx t
    · exact hy t
  have hγ₀ : 0 < γ / 2 := by positivity
  have hγ₁ : γ / 2 < γ := by linarith
  obtain ⟨T, hCert, b, hb, hS⟩ := exists_trineSpatial_fullSection_of_decay u hγ₀
    (hγu D hH hround x y u (γ / 2) hγ₀ hγ₁) a ha δ hδ
  refine ⟨T, hCert, b, hb, hS, contDiffOn_trineSpatialCanonicalRoundReadout u T, ?_⟩
  intro out
  obtain ⟨U, hU, haU, hJ⟩ := hround (k out)
  exact trineSpatialCanonicalRoundReadout_eventually_constant u T out (ha out) hU haU hJ

end JainFirst.Pairwise.TrineAmbient
