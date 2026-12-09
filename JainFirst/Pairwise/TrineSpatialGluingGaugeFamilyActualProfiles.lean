module

public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeActual
public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated

/-!
# The actual translated projector profiles and their first derivatives

The derivative profile is obtained from the compactified native projector jet.
It is continuous in the supremum norm and equals the ordinary derivative of
the literal translated trace projection.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Fibre" => TrineArcFibre
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Point" => ℝ × ℝ

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- Norm continuity of the actual longitudinal projector profile. -/
theorem continuous_trineSpatialGluingProjectionLine
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (j : Bool) :
    Continuous (fun a ↦ trineSpatialGluingProjectionLine u T a j) :=
  (BoundedContinuousFunction.continuous_compContinuous
    ⟨fun s : ℝ ↦ (s,0), continuous_id.prodMk continuous_const⟩).comp
      (continuous_trineSpatialGluingTraceProjectionTranslated u T j)

/-- Each actual translated projector profile is smooth in its longitudinal variable. -/
theorem contDiff_trineSpatialGluingProjectionLine
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (a : ℝ) (j : Bool) :
    ContDiff ℝ ∞ (trineSpatialGluingProjectionLine u T a j) := by
  have he : (fun s : ℝ ↦ trineSpatialGluingTraceProjection u T j (stripParameter (s+a))) =
      (trineSpatialGluingProjectionLine u T a j : ℝ → Endo) := by
    funext s
    exact (trineSpatialGluingProjectionLine_apply u T a j s).symm
  rw [← he]
  exact (contDiff_trineSpatialGluingTraceProjection u T j).comp
    (contDiff_id.add contDiff_const)

/-- The derivative of the translated projector is the translated original derivative. -/
theorem deriv_trineSpatialGluingProjectionLine
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (a : ℝ) (j : Bool) (s : ℝ) :
    deriv (trineSpatialGluingProjectionLine u T a j) s =
      deriv (fun r : ℝ ↦ trineSpatialGluingTraceProjection u T j (stripParameter r)) (s+a) := by
  let f (r : ℝ) := trineSpatialGluingTraceProjection u T j (stripParameter r)
  have hf : ContDiff ℝ ∞ f := contDiff_trineSpatialGluingTraceProjection u T j
  have hShift : HasDerivAt (fun r : ℝ ↦ r+a) 1 s := by
    simpa only [id_eq] using (hasDerivAt_id s).add_const a
  have h := ((hf.differentiable (by simp) (s+a)).hasDerivAt).scomp s hShift
  have he : (fun r : ℝ ↦ f (r+a)) = trineSpatialGluingProjectionLine u T a j := by
    funext r
    exact (trineSpatialGluingProjectionLine_apply u T a j r).symm
  simpa only [Function.comp_def, he, one_smul] using h.deriv

/-- Native certified tails produce a norm-continuous family of actual derivative
profiles, with no derivative-continuity hypothesis on the sought gauge. -/
theorem exists_trineSpatialGluingProjectionLineDerivative
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : NativeInterface.ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out) :
    ∃ dp : ℝ → Bool → ℝ →ᵇ Endo,
      (∀ j, Continuous (fun b ↦ dp b j)) ∧
      ∀ b j s, dp b j s = deriv (trineSpatialGluingProjectionLine u T b j) s := by
  have hJet (j : Bool) :=
    exists_trineSpatialGluingTraceProjectionJetTranslated u T hCert hγ hDecay a ha j
  choose J hCont hApply using hJet
  let read : (Endo × Endo) →L[ℝ] Endo := ContinuousLinearMap.snd ℝ Endo Endo
  let dp (b : ℝ) (j : Bool) := read.compLeftContinuousBounded ℝ
    ((J j b).compContinuous ⟨fun s : ℝ ↦ (s,0), continuous_id.prodMk continuous_const⟩)
  refine ⟨dp, fun j ↦ ?_, fun b j s ↦ ?_⟩
  · exact (read.compLeftContinuousBounded ℝ).continuous.comp
      ((BoundedContinuousFunction.continuous_compContinuous
        ⟨fun s : ℝ ↦ (s,0), continuous_id.prodMk continuous_const⟩).comp (hCont j))
  · change (J j b (s,0)).2 = _
    rw [hApply, deriv_trineSpatialGluingProjectionLine]

end JainFirst.Pairwise.TrineAmbient
