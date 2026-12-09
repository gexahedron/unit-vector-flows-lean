module

public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeNeighborhood
public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated
public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets
public import JainFirst.Pairwise.TrineHeightDecay
public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight

/-!
# Actual local source gauges for translated trine components

The compact native projectors, their genuine smooth longitudinal
profiles, and their derived first-jet bounds construct local weighted
source identifications for every original trine component. The height
case supplies the decay hypotheses from its existing uniform asymptotic
theorem. The source spaces retain the original product norm and weight.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Fibre" => TrineArcFibre
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- Restriction of the genuine translated edge projector to its real
longitudinal coordinate. -/
@[expose] def trineSpatialGluingProjectionLine (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (a : ℝ) (j : Bool) :
    ℝ →ᵇ Endo :=
  (trineSpatialGluingTraceProjectionTranslated u T j a).compContinuous
    ⟨fun s ↦ (s,0),continuous_id.prodMk continuous_const⟩

theorem trineSpatialGluingProjectionLine_apply (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (a : ℝ) (j : Bool) (s : ℝ) :
    trineSpatialGluingProjectionLine u T a j s =
      trineSpatialGluingTraceProjection u T j (stripParameter (s+a)) :=
  trineSpatialGluingTraceProjectionTranslated_apply u T j a (s,0)

/-- The native smooth strip and its certified transport supply all
projector hypotheses. No source gauge, projector regularity, or bound
is assumed. The conclusion constructs actual gauges for nearby shifts. -/
theorem eventually_trineSpatial_translatedSourceGauge
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : NativeInterface.ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (a₀ : ℝ) :
    ∀ᶠ b in 𝓝 a₀,
      Nonempty (WeightedSourceGauge
        (fun j s ↦ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+a₀))
        (fun j s ↦ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+b))) := by
  let p := trineSpatialGluingProjectionLine u T
  let P (b : ℝ) (j : Bool) (s : ℝ) :=
    trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+b)
  have hCont (j : Bool) : Continuous (fun b ↦ p b j) :=
    (BoundedContinuousFunction.continuous_compContinuous
      ⟨fun s : ℝ ↦ (s,0),continuous_id.prodMk continuous_const⟩).comp
        (continuous_trineSpatialGluingTraceProjectionTranslated u T j)
  have hSmooth (b : ℝ) (j : Bool) : ContDiff ℝ ∞ (p b j) := by
    have hEq : (fun s : ℝ ↦ trineSpatialGluingTraceProjection u T j (stripParameter (s+b))) =
        (p b j : ℝ → Endo) := by
      funext s
      exact (trineSpatialGluingProjectionLine_apply u T b j s).symm
    rw [← hEq]
    exact (contDiff_trineSpatialGluingTraceProjection u T j).comp
      (contDiff_id.add contDiff_const)
  have hIdem (b : ℝ) (j : Bool) (s : ℝ) : p b j s * p b j s = p b j s :=
    trineSpatialGluingTraceProjectionTranslated_idempotent u T j b (s,0)
  have hPlane (b : ℝ) (j : Bool) (s : ℝ) (v : Fibre) : p b j s v = v ↔ v ∈ P b j s :=
    trineSpatialGluingTraceProjectionTranslated_eq_self_iff u T j b (s,0) v
  let e := trineSpatialReferenceCoordinates u.map T D
  let M := ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hBound (b : ℝ) (j : Bool) (s : ℝ) : ‖p b j s‖ ≤ M := by
    rw [trineSpatialGluingProjectionLine_apply]
    exact norm_trineSpatialGluingTraceProjectionWithReadout_le u.map T e
      (trineMaslovStripSupport u) j (stripParameter (s+b))
  obtain ⟨K,hK,hDeriv⟩ :=
    exists_trineSpatialGluingTraceProjection_deriv_bound u T hCert hγ hDecay a ha
  have hD (b : ℝ) (j : Bool) (s : ℝ) : ‖deriv (p b j) s‖ ≤ K := by
    let f (r : ℝ) := trineSpatialGluingTraceProjection u T j (stripParameter r)
    have hf : ContDiff ℝ ∞ f := contDiff_trineSpatialGluingTraceProjection u T j
    have hShift : HasDerivAt (fun r : ℝ ↦ r+b) 1 s := by
      simpa only [id_eq] using (hasDerivAt_id s).add_const b
    have h := ((hf.differentiable (by simp) (s+b)).hasDerivAt).scomp s hShift
    have hEq : (fun r : ℝ ↦ f (r+b)) = p b j := by
      funext r
      exact (trineSpatialGluingProjectionLine_apply u T b j r).symm
    have hDer : deriv (p b j) s = deriv f (s+b) := by
      simpa only [Function.comp_def,hEq,one_smul] using h.deriv
    rw [hDer]
    exact hDeriv j (s+b)
  filter_upwards [eventually_weightedSourceGauge_of_projectionProfiles P p hCont hSmooth
    hIdem hPlane hM hK hBound hD a₀] with b hb
  exact ⟨hb.choose⟩

/-- In the actual prescribed-height setting all geometric hypotheses of
the local translated-source gauge theorem are produced from the retained
datum and certified transport. This does not yet identify the full
central spliced trace domain. -/
theorem eventually_trineHeight_translatedSourceGauge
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
    ∀ᶠ b in 𝓝 a₀,
      Nonempty (WeightedSourceGauge
        (fun j s ↦ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+a₀))
        (fun j s ↦ trineSpatialPlanes u.map T (trineSpatialStripEdges u) j (s+b))) := by
  obtain ⟨γ,hγ,hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  let k := trineHeightEndLabels ε hε hπ hH input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  exact eventually_trineSpatial_translatedSourceGauge u T hCert (half_pos hγ)
    (hDecay D hH hRound input output u (γ/2) (half_pos hγ) (half_lt_self hγ)) a ha a₀

end JainFirst.Pairwise.TrineAmbient
