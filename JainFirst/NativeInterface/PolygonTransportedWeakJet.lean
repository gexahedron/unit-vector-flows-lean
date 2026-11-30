module

public import JainFirst.NativeInterface.PolygonWeakGlobalJet
public import JainFirst.NativeInterface.PolygonSourceInterior
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables

/-! Completed displacements retain their genuine weak derivative in the
physical coordinates of the moving polygon. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M] {n : ℕ} {d e : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

/-- Local (W¹,ᵖ) and the ordinary chain rule in the literal moving domain
follow from the actual inverse source transport and the original completed jet. -/
theorem transportedValue_openDisc_weakJet (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    (v : PolygonW1p S d F p) :
    let value := T.valueAt v ∘ σ
    let D (w : ℂ) := ((polygonEuclideanJetCoefficient S (σ w) (v.val (σ w))).2).comp (fderiv ℝ σ w)
    ContinuousOn value Floer.openDisc ∧ MemLpLoc p Floer.openDisc value ∧
      HasWeakFDerivOn volume ⟨Floer.openDisc, isOpen_ball⟩ value D ∧ MemLpLoc p Floer.openDisc D := by
  let F₀ := Floer.openDisc
  let u := T.valueAt v
  let D₀ (w : ℂ) := (polygonEuclideanJetCoefficient S w (v.val w)).2
  have hsub₀ := DiscBoundaryExpansion.openDisc_subset_surface d
  have hsub₁ := DiscBoundaryExpansion.openDisc_subset_surface e
  have hsmooth : ContDiffOn ℝ 1 σ F₀ := (hσ.of_le (by simp)).mono hsub₁
  have hmaps : MapsTo σ F₀ F₀ := mapsTo_polygonTransport_openDisc hσ hτ hMapsInv hMaps hInvInv hInv
  have hinj : InjOn σ F₀ := hInvInv.injOn.mono hsub₁
  have hdet (w : ℂ) (hw : w ∈ F₀) : (fderiv ℝ σ w).det ≠ 0 :=
    fderiv_polygonTransport_det_ne_zero hσ hτ hMapsInv hMaps hInvInv hInv hw
  have hu : ContinuousOn (u ∘ σ) F₀ :=
    ((T.continuousOn_valueAt v).mono hsub₀).comp hsmooth.continuousOn hmaps
  have hD : MemLpLoc p F₀ D₀ := by
    apply memLpLoc_iff.2
    intro K hK hKc
    have h := (polygonW1p_memLpLoc_physicalJet hS v).clm_comp
      (ContinuousLinearMap.snd ℝ V (ℂ →L[ℝ] V))
    exact (memLpLoc_iff.1 h) K (hK.trans hsub₀) hKc
  refine ⟨hu, hu.memLpLoc, ?_, hD.comp_fderiv_contDiffOn_diffeo isOpen_ball hsmooth hinj hdet
    subset_rfl hmaps⟩
  exact (T.valueAt_hasWeakFDeriv_openDisc hS v).comp_contDiffOn_diffeo hsmooth hinj hdet hmaps

end JainFirst.NativeInterface.PolygonValueTube
