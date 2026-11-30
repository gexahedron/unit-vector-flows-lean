module

public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
public import JainFirst.NativeInterface.V2.HarmonicBlockAmbientTarget
public import JainFirst.NativeInterface.PolygonTubeResidual
public import JainFirst.Analysis.LocalHadamardFactor
public import JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures

/-! Actual principal and zeroth polygon residual coefficients on finite physical features. -/

open Function Manifold Matrix Metric Set TauCeti
open JainFirst.Analysis
open scoped ContDiff Manifold Matrix.Norms.Operator

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private theorem contDiffOn_polygonTubePrincipal_reframe
    {P A F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} {b : P → ℝ × ℝ} {read : P → A →L[ℝ] F}
    {J : P → A →L[ℝ] A} {v : P → F →L[ℝ] A}
    (hb : ContDiffOn ℝ ∞ b U) (hRead : ContDiffOn ℝ ∞ read U)
    (hJ : ContDiffOn ℝ ∞ J U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun p ↦ polygonTubePrincipal (b p) ((read p).comp ((J p).comp (v p)))) U := by
  have hJv : ContDiffOn ℝ ∞ (fun p ↦ (J p).comp (v p)) U := hJ.clm_comp hv
  have hc : ContDiffOn ℝ ∞ (fun p ↦ (read p).comp ((J p).comp (v p))) U := hRead.clm_comp hJv
  exact (contDiff_polygonTubePrincipal (V := F)).comp_contDiffOn (hb.prodMk hc)

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option JainFirst.Floer.V2.Label)

local notation "D" => Dart E
local notation "Pₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "S" => ((Fin (n-2) → ℝ) × ℂ)
local notation "Base" => (S × (Z × (Z × Z)))
local notation "Q" => (Base × Fibre)
local notation "Jet" => (Fibre × Fibre × Fibre)

variable (x₀ : Dart E → UnitSphere) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)} (P : O → O → StripData form) (X : Fin (n+1) → O)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)

local notation "T" => graphPolygonTransportAmbient G φ labels x₀
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels x₀ hn d₀ δ
local notation "rinput" => graphPolygonResidualTargetInput G φ labels x₀

local notation "Frozen" => graphPolygonResidualFrozen G φ labels x₀ hn d₀ δ P X J hJ
local notation "Principal" => graphPolygonResidualPrincipal G φ labels x₀ hn d₀ δ P X J hJ

theorem contDiffOn_graphPolygonResidualPrincipal :
    ContDiffOn ℝ ∞ (graphPolygonResidualPrincipal G φ labels x₀ hn d₀ δ P X J hJ) (Ω) := by
  let read := graphPolygonResidualTubeInput (E := E) (n := n)
  have hRead : ContDiffOn ℝ ∞ read (Ω) := (contDiff_graphPolygonResidualTubeInput (E := E) (n := n)).contDiffOn
  have hMaps : MapsTo read (Ω) (graphPolygonAmbientCoefficientGuard G φ labels x₀) := fun _ h ↦ h.2
  have hR := (contDiffOn_graphPolygonAmbientRead G φ labels x₀).comp hRead hMaps
  have hV := (contDiff_graphPolygonAmbientVertical G φ labels x₀).comp_contDiffOn hRead
  have hJ' := (harmonicBlockAmbientStructure_contDiffOn D hn d₀ δ P X J hJ).comp
    (contDiff_graphPolygonResidualTargetInput G φ labels x₀).contDiffOn
    (graphPolygonResidualTargetInput_mapsTo G φ labels x₀ hn d₀ δ)
  have hb := contDiffOn_graphPolygonResidualPartner G φ labels x₀ hn d₀ δ
  unfold graphPolygonResidualPrincipal
  exact contDiffOn_polygonTubePrincipal_reframe hb hR hJ' hV

theorem contDiffOn_graphPolygonResidualCoefficients {U : Set Base} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω)) :
    ContDiffOn ℝ ∞ (graphPolygonResidualLinearCoefficient G φ labels x₀ hn d₀ δ P X J hJ) (U ×ˢ ball 0 r) ∧
    ContDiffOn ℝ ∞ (graphPolygonResidualWindowCoefficient G φ labels x₀ hn d₀ δ P X J hJ) (U ×ˢ ball 0 r) := by
  have hP := (contDiffOn_graphPolygonResidualPrincipal G φ labels x₀ hn d₀ δ P X J hJ).mono hGuard
  have hF := (contDiffOn_graphPolygonResidualFrozen G φ labels x₀ hn d₀ δ P X J hJ).mono hGuard
  have hB := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r) (mem_ball_self hr) hF
  refine ⟨hP.add (hB.clm_comp contDiffOn_const),?_⟩
  exact (ContinuousLinearMap.smulRightL ℝ ℝ Fibre (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp_contDiffOn
    (hF.comp (contDiff_fst.prodMk contDiff_const).contDiffOn (fun _ h ↦ ⟨h.1,mem_ball_self hr⟩))

end JainFirst.NativeInterface.V2
