module

public import JainFirst.NativeInterface.PolygonPullbackResidual
public import JainFirst.Analysis.ManifoldFibreGraph
import Mathlib.Tactic.Module

/-! Exact first chain rule for the literal polygon residual in a moving
fibre chart. On the core it reads both original derivative components. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Analysis
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

section Coefficients

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The principal coefficient in the two native source slots. The complex
partner coordinates coincide with the second basis direction on each end. -/
def polygonTubePrincipal (b : ℝ × ℝ) (J : V →L[ℝ] V) : V × V × V →L[ℝ] V :=
  ((b.1 • ContinuousLinearMap.id ℝ V - J).comp
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))) +
  ((b.2 • ContinuousLinearMap.id ℝ V).comp
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))))

@[simp]
theorem polygonTubePrincipal_apply (b : ℝ × ℝ) (J : V →L[ℝ] V) (q : V × V × V) :
    polygonTubePrincipal b J q = b.1 • q.2.1 - J q.2.1 + b.2 • q.2.2 := rfl

theorem contDiff_polygonTubePrincipal :
    ContDiff ℝ ∞ (fun (z : (ℝ × ℝ) × (V →L[ℝ] V)) ↦ polygonTubePrincipal z.1 z.2) :=
  (( ((contDiff_fst.comp contDiff_fst).smul contDiff_const).sub contDiff_snd).clm_comp
    contDiff_const).add (((contDiff_snd.comp contDiff_fst).smul contDiff_const).clm_comp contDiff_const)

end Coefficients

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : Domain n}

/-- The framed full polygon residual has the actual principal two-slot term and
the actual residual of the spatial tube with its fibre displacement frozen. -/
theorem frame_cylindricalPolygonResidual_eq_tube {S : SobolevData}
    (hS : S.Valid d) (Q : Perturbation (form := form) e) (u : ℂ → M)
    {τ σ : ℂ → ℂ} (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (τ w))
    (tube : ℂ × E → M) (ξ : ℂ → E) (hξ : DifferentiableAt ℝ ξ w)
    (hTube : MDifferentiableAt 𝓘(ℝ, ℂ × E) I tube (w, ξ w))
    (hGraph : u ∘ τ =ᶠ[𝓝 w] fun z ↦ tube (z, ξ z))
    (F : E ≃L[ℝ] E)
    (hFrame : ∀ v : E, F.symm v = (mfderiv 𝓘(ℝ, E) I (fun q ↦ tube (w, q)) (ξ w) v : E)) :
    let x := u (τ w)
    let a := polygonSourceDirection S d τ w
    let b := polygonPartnerCoordinates S d e τ σ w
    let J : E →L[ℝ] E := (Q.complexStructure (τ w)).toEndomorphism x
    let K : ℂ → E := fun v ↦ form.hamiltonianVectorField (fun y ↦ Q.hamiltonianForm (τ w) y v) x
    let U : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ tube (z, ξ w)) w
    F (cylindricalPolygonResidual S d Q τ u w : E) =
      polygonTubePrincipal b (F.toContinuousLinearMap.comp (J.comp F.symm.toContinuousLinearMap))
        (ξ w, fderivWithin ℝ ξ d.surface w (S.first w),
          fderivWithin ℝ ξ d.surface w (S.second w)) +
      F ((b.1 • U (S.first w) + b.2 • U (S.second w) - K (Complex.I * a)) -
        J (U (S.first w) - K a)) := by
  dsimp only
  let U : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ tube (z, ξ w)) w
  have hRead (v : ℂ) : (polygonReferenceDerivative (I := I) τ u w v : E) =
      U v + F.symm (fderiv ℝ ξ w v) := by
    unfold polygonReferenceDerivative
    rw [hGraph.mfderiv_eq]
    exact (mfderiv_fibreGraph_apply tube hTube hξ v).trans
      (congrArg (U v + ·) (hFrame (fderiv ℝ ξ w v)).symm)
  have hmem := mem_of_superset (Metric.isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  rw [cylindricalPolygonResidual_eq_referenceDerivative hS Q u hτ hσ hMaps hMapsInv
    hInv hInvInv hw hu, fderivWithin_of_mem_nhds hmem]
  dsimp only
  let x := u (τ w)
  let b := polygonPartnerCoordinates S d e τ σ w
  let a := polygonSourceDirection S d τ w
  let J : E →L[ℝ] E := (Q.complexStructure (τ w)).toEndomorphism x
  let K (v : ℂ) : E := form.hamiltonianVectorField (fun y ↦ Q.hamiltonianForm (τ w) y v) x
  let d₁ : E := polygonReferenceDerivative (I := I) τ u w (S.first w)
  let d₂ : E := polygonReferenceDerivative (I := I) τ u w (S.second w)
  let ξ₁ := fderiv ℝ ξ w (S.first w)
  let ξ₂ := fderiv ℝ ξ w (S.second w)
  change F ((b.1 • d₁ + b.2 • d₂ - K (Complex.I * a)) - J (d₁ - K a)) =
    polygonTubePrincipal b (F.toContinuousLinearMap.comp (J.comp F.symm.toContinuousLinearMap))
      (ξ w, ξ₁, ξ₂) +
      F ((b.1 • U (S.first w) + b.2 • U (S.second w) - K (Complex.I * a)) -
        J (U (S.first w) - K a))
  have h₁ : d₁ = U (S.first w) + F.symm ξ₁ := hRead _
  have h₂ : d₂ = U (S.second w) + F.symm ξ₂ := hRead _
  rw [h₁, h₂, polygonTubePrincipal_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_add, map_smul,
    map_sub, ContinuousLinearEquiv.apply_symm_apply]
  module

end JainFirst.NativeInterface
