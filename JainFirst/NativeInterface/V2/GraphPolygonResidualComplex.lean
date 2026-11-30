module

public import JainFirst.NativeInterface.V2.GraphPolygonResidualCoefficients
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! The almost complex coefficient in the exact finite polygon residual,
read in the actual vertical tube frame. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (x₀ : Dart E → UnitSphere) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (P : O → O → StripData form) (X : Fin (n + 1) → O)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "S" => ((Fin (n-2) → ℝ) × ℂ)
local notation "Base" => (S × (Z × (Z × Z)))
local notation "Q" => (Base × Fibre)
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels x₀ hn d₀ δ
local notation "T" => graphPolygonTransportAmbient G φ labels x₀

/-- The exact complex operator inside the principal coefficient of the
native cylindrical residual. -/
def graphPolygonResidualComplex (q : Q) : Fibre →L[ℝ] Fibre :=
  let a := graphPolygonResidualTubeInput q
  let R := graphPolygonAmbientRead G φ labels x₀ a
  let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ (q.1.1, (T) a)
  R.comp (J'.comp (fiberDerivative (T) a))

/-- The actual principal part uses this same framed complex operator. -/
theorem graphPolygonResidualPrincipal_eq (q : Q) :
    graphPolygonResidualPrincipal G φ labels x₀ hn d₀ δ P X J hJ q =
      polygonTubePrincipal (harmonicTransportedPartner hn d₀ δ q.1.1)
        (graphPolygonResidualComplex G φ labels x₀ hn d₀ P X J hJ q) := by
  unfold graphPolygonResidualPrincipal graphPolygonResidualComplex graphPolygonResidualTargetInput
  rfl

/-- Smoothness of the original framed principal structure in operator norm. -/
theorem contDiffOn_graphPolygonResidualComplex :
    ContDiffOn ℝ ∞ (graphPolygonResidualComplex G φ labels x₀ hn d₀ P X J hJ) (Ω) := by
  let read := graphPolygonResidualTubeInput (E := E) (n := n)
  have hRead : ContDiffOn ℝ ∞ read (Ω) := (contDiff_graphPolygonResidualTubeInput (E := E) (n := n)).contDiffOn
  have hR := (contDiffOn_graphPolygonAmbientRead G φ labels x₀).comp hRead fun _ h ↦ h.2
  have hV := (contDiff_graphPolygonAmbientVertical G φ labels x₀).comp_contDiffOn hRead
  have hJ' := (harmonicBlockAmbientStructure_contDiffOn D hn d₀ δ P X J hJ).comp
    (contDiff_graphPolygonResidualTargetInput G φ labels x₀).contDiffOn
    (graphPolygonResidualTargetInput_mapsTo G φ labels x₀ hn d₀ δ)
  exact hR.clm_comp (hJ'.clm_comp hV)

end JainFirst.NativeInterface.V2
