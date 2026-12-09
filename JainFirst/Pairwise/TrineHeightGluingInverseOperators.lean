module

public import JainFirst.Pairwise.TrineSpatialGluingCommutatorNonlinear

/-!
# Independence of the native splice coefficient from the tube witness

Every admissible physical tube packet at a fixed neck length has the
same whole finite equation and background. Its native centre coefficient
is therefore the same bounded symbol, irrespective of the selected
radius witness or auxiliary proof fields.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "PairFeatures" => TrineSpatialFeatures × TrineSpatialFeatures × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D middle output} {v : Strip D input middle}
  {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {δ : ℝ} {L : TrineSpatialGluingComponent u T δ} {R : TrineSpatialGluingComponent v S δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre} {eL eR : Fibre ≃L[ℝ] Fibre}
  {N : TrineGluingMiddleCoefficientData u v T S ψ eL eR}
  {A : TrineGluingWholeCoefficientData L R ψ eL eR N}
  {r : ℝ} {W : Set PairFeatures} {rChart ℓ : ℝ}

/-- The native coefficient is determined by the common actual finite
equation, rather than by a choice of its physical tube packet. -/
theorem TrineGluingNonlinearTubeData.coefficient_eq
    (C C' : TrineGluingNonlinearTubeData L R ψ B eL eR N A r W rChart ℓ) :
    C.coefficient = C'.coefficient := by
  apply Lp.ext
  filter_upwards [C.coefficient_ae, C'.coefficient_ae] with z hC hC'
  apply ContinuousLinearMap.ext
  intro j
  exact (hC j).trans (hC' j).symm

end JainFirst.Pairwise.TrineAmbient
