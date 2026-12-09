module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous

/-!
# Chosen continuous source gauges for actual translated trine components

The actual native projector jets supply the continuous local family. Its
forward and inverse first jets are norm-continuous, and it identifies the
literal weighted completions at every original nonnegative weight.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Fibre" => TrineArcFibre
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- The selected continuous family for the actual translated component planes.
All projector and first-jet regularity is produced from the native data. -/
@[expose] def trineSpatialContinuousTranslatedSourceGaugeFamily
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : NativeInterface.ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (a₀ : ℝ) :
    ContinuousWeightedSourceGaugeFamily
      (fun b j s ↦ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+b)) a₀ := by
  let dp := (exists_trineSpatialGluingProjectionLineDerivative u T hCert hγ hDecay a ha).choose
  have hdp := (exists_trineSpatialGluingProjectionLineDerivative u T hCert hγ hDecay a ha).choose_spec
  exact projectionContinuousWeightedSourceGaugeFamily
    (fun b j s ↦ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+b))
    (trineSpatialGluingProjectionLine u T) dp
    (continuous_trineSpatialGluingProjectionLine u T) hdp.1
    (contDiff_trineSpatialGluingProjectionLine u T) hdp.2
    (fun b j s ↦ trineSpatialGluingTraceProjectionTranslated_idempotent u T j b (s,0))
    (fun b j s v ↦ trineSpatialGluingTraceProjectionTranslated_eq_self_iff u T j b (s,0) v) a₀

/-- The prescribed-height setting supplies the decay data required for the chosen
continuous family. The original component planes and source weights are retained. -/
@[expose] def trineHeightContinuousTranslatedSourceGaugeFamily
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (a₀ : ℝ) :
    ContinuousWeightedSourceGaugeFamily
      (fun b j s ↦ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+b)) a₀ := by
  let γ := (exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ).choose
  have hg := (exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ).choose_spec
  let k := trineHeightEndLabels ε hε hπ hH input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  exact trineSpatialContinuousTranslatedSourceGaugeFamily u T hCert (half_pos hg.1)
    (hg.2 D hH hRound input output u (γ/2) (half_pos hg.1) (half_lt_self hg.1)) a ha a₀

end JainFirst.Pairwise.TrineAmbient
