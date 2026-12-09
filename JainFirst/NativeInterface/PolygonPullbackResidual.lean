module

public import JainFirst.NativeInterface.PolygonSourceFrame
public import JainFirst.NativeInterface.PolygonEndResidual

/-! The nonlinear residual of a transported map is written in the original
source directions, with the actual one-form evaluated on the pushed vectors. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : Domain n}

/-- The actual differential of the pulled-back map, in its original fibre. -/
def polygonReferenceDerivative (τ : ℂ → ℂ) (u : ℂ → M) (w : ℂ) :
    ℂ →L[ℝ] TangentSpace I (u (τ w)) :=
  mfderiv 𝓘(ℝ, ℂ) I (u ∘ τ) w

/-- Pointwise pullback of the genuine cylindrical polygon residual. The complex
partner is formed on the transported disc before its inverse pullback. -/
theorem cylindricalPolygonResidual_eq_referenceDerivative {S : SobolevData}
    (hS : S.Valid d) (Q : Perturbation (form := form) e) (u : ℂ → M)
    {τ σ : ℂ → ℂ} (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (τ w)) :
    let x := u (τ w)
    let a := polygonSourceDirection S d τ w
    let b := polygonPartnerCoordinates S d e τ σ w
    let A := polygonReferenceDerivative (I := I) τ u w
    let X := fun v : ℂ ↦ form.hamiltonianVectorField (fun y ↦ Q.hamiltonianForm (τ w) y v) x
    cylindricalPolygonResidual S d Q τ u w =
      (b.1 • A (S.first w) + b.2 • A (S.second w) - X (Complex.I * a)) -
        Q.complexStructure (τ w) x (A (S.first w) - X a) := by
  dsimp only
  let a := polygonSourceDirection S d τ w
  let A := polygonReferenceDerivative (I := I) τ u w
  let DX : ℂ →L[ℝ] ℂ := fderivWithin ℝ τ d.surface w
  let DInv : ℂ →L[ℝ] ℂ := fderivWithin ℝ σ e.surface (τ w)
  have hws := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have hwd := hMaps hws
  have hmem := mem_of_superset (isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hτdiff := ((hτ w hws).differentiableWithinAt (by simp)).differentiableAt hmem
  have hRight := fderivWithin_polygonTransport_leftInverse hσ hτ hMapsInv hInvInv hwd
  rw [hInv hws] at hRight
  change DX.comp DInv = ContinuousLinearMap.id ℝ ℂ at hRight
  have hPartner : DX (DInv (Complex.I * a)) = Complex.I * a :=
    DFunLike.congr_fun hRight (Complex.I * a)
  have hChain := mfderiv_comp w hu hτdiff.mdifferentiableAt
  rw [mfderiv_eq_fderiv, ← fderivWithin_of_mem_nhds hmem] at hChain
  have hPull (v : ℂ) : A v = mfderiv 𝓘(ℝ, ℂ) I u (τ w) (DX v) :=
    DFunLike.congr_fun hChain (v : ℂ)
  have hFirst : A (S.first w) = mfderiv 𝓘(ℝ, ℂ) I u (τ w) a := hPull _
  have hSecond : (polygonPartnerCoordinates S d e τ σ w).1 • A (S.first w) +
      (polygonPartnerCoordinates S d e τ σ w).2 • A (S.second w) =
      mfderiv 𝓘(ℝ, ℂ) I u (τ w) (Complex.I * a) := by
    let A₀ : ℂ →L[ℝ] E := A
    change (polygonPartnerCoordinates S d e τ σ w).1 • A₀ (S.first w) +
      (polygonPartnerCoordinates S d e τ σ w).2 • A₀ (S.second w) = _
    rw [← linear_apply_polygonPartnerCoordinates hS τ σ hws A₀]
    change A (DInv (Complex.I * a)) = _
    rw [hPull, hPartner]
  rw [cylindricalPolygonResidual, Floer.PolygonData.residualAlong,
    Q.derivative_eq_mfderiv_sub_hamiltonianForm u hwd (Complex.I * a),
    Q.derivative_eq_mfderiv_sub_hamiltonianForm u hwd a, hSecond, hFirst]

end JainFirst.NativeInterface
