module

public import JainFirst.Unconditional.Extraction.EnergyArea.PolygonEndHamiltonian
public import JainFirst.Unconditional.Extraction.EnergyArea.EndIntegratedStokes
public import JainFirst.Native.CompactnessEnergy

/-! The integrated energy identity for literal polygons with Hamiltonian ends. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))
  {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon D L chord)

include coord in
/-- Stokes with the actual Hamiltonian one-form proves the full integrated
energy identity, retaining the action at every puncture. The analytic inputs
are area integrability and an integrable curvature majorant. -/
theorem polygon_energy_identity_with_ends (hσ : form.IsNondegenerate)
    (pair : Fin (n + 1) → StripData form)
    (hEnds : ∀ i, ∀ q ∈ interior (endHalfStrip (decide (i = 0))), ∀ v : ℝ × ℝ,
      D.hamiltonianForm ((D.endChart i).toFun q) (u.toFun ((D.endChart i).toFun q))
          (fderiv ℝ (D.endChart i).toFun q v) =
        v.2 * (pair i).hamiltonian (q.2, u.toFun ((D.endChart i).toFun q)))
    (hBoundary : ∀ w ∈ d.surface, w ∈ discBoundary →
      D.hamiltonianForm w (u.toFun w) (Complex.I * w) = 0)
    (hArea : IntegrableOn (NativeCompactness.areaDensity form u.toFun) openDisc)
    (hCurvature : ∃ g : ℂ → ℝ, IntegrableOn g openDisc ∧
      ∀ w ∈ openDisc, |NativeCompactness.curvature D w (u.toFun w)| ≤ g w) :
    IntegrableOn (fun w ↦ NativeCompactness.curvature D w (u.toFun w)) openDisc ∧
      u.energy = (∫ w in openDisc, NativeCompactness.areaDensity form u.toFun w) +
        (∑ i, endOrientation i * ∫ t in Ioo (0 : ℝ) 1,
          (pair i).hamiltonian (t, chord i (chordParameter t))) -
        ∫ w in openDisc, NativeCompactness.curvature D w (u.toFun w) := by
  classical
  let α := polygonHamiltonianForm D u
  let C (i : Fin (n + 1)) := endOrientation i * ∫ t in Ioo (0 : ℝ) 1,
    (pair i).hamiltonian (t, chord i (chordParameter t))
  have hα := contDiffOn_polygonHamiltonianForm D u
  have hPoint (w : ℂ) (hw : w ∈ openDisc) :
      D.energyDensity u.toFun w = NativeCompactness.areaDensity form u.toFun w +
        extDeriv α w ![1, Complex.I] - NativeCompactness.curvature D w (u.toFun w) := by
    rw [polygonHamiltonianForm_exterior D u hw]
    exact NativeCompactness.energyDensity_eq_area_add_exterior_sub_curvature D hσ hw
      ((u.smooth.mono (DiscBoundaryExpansion.openDisc_subset_surface d)).contMDiffAt
        (isOpen_ball.mem_nhds hw) |>.mdifferentiableAt (by simp))
  have hExtMeas : AEStronglyMeasurable (fun w ↦ extDeriv α w ![1, Complex.I])
      (volume.restrict openDisc) := by
    have hc : ContinuousOn (fun w ↦ extDeriv α w ![1, Complex.I]) openDisc :=
      continuousOn_extDeriv_openDisc
        ((hα.mono (DiscBoundaryExpansion.openDisc_subset_surface d)).of_le (by simp))
    exact hc.aestronglyMeasurable isOpen_ball.measurableSet
  have hRMeas : AEStronglyMeasurable (fun w ↦ NativeCompactness.curvature D w (u.toFun w))
      (volume.restrict openDisc) := by
    refine ((hArea.aestronglyMeasurable.add hExtMeas).sub u.finiteEnergy.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
    simp only [Pi.sub_apply, Pi.add_apply, hPoint w hw]
    ring
  obtain ⟨g, hg, hgR⟩ := hCurvature
  have hR : IntegrableOn (fun w ↦ NativeCompactness.curvature D w (u.toFun w)) openDisc := by
    apply hg.mono' hRMeas
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
    exact (Real.norm_eq_abs _).trans_le (hgR w hw)
  have hExt : IntegrableOn (fun w ↦ extDeriv α w ![1, Complex.I]) openDisc := by
    refine ((u.finiteEnergy.sub hArea).add hR).congr_fun ?_ isOpen_ball.measurableSet
    intro w hw
    simp only [Pi.add_apply, Pi.sub_apply, hPoint w hw]
    ring
  choose B hB using fun i ↦ exists_endHamiltonianValue_bound D u (pair i) i
  have hMatch (i : Fin (n + 1)) :
      ∀ q ∈ interior (endHalfStrip (decide (i = 0))), ∀ v : ℝ × ℝ,
        α ((D.endChart i).toFun q) (fun _ ↦ fderiv ℝ (D.endChart i).toFun q v) =
          v.2 * endHamiltonianValue D u (pair i) i q := by
    intro q hq v
    rw [endHamiltonianValue_eq D u (pair i) i (interior_subset hq)]
    simpa only [α, polygonHamiltonianForm_apply, PolygonData.hamiltonianForm_apply] using hEnds i q hq v
  have hStokes : (∫ w in openDisc, extDeriv α w ![1, Complex.I]) = ∑ i, C i := by
    apply integral_extDeriv_eq_sum_endResidues D coord hα hExt
      (fun w hw hb ↦ by
        simpa only [α, polygonHamiltonianForm_apply, PolygonData.hamiltonianForm_apply] using
          hBoundary w hw hb)
      (fun R hR i ↦ integrableOn_endMaskFlux D coord α i (endHamiltonianValue D u (pair i) i)
        (continuous_endHamiltonianValue D u (pair i) i) (hB i) (hMatch i) hR) C
    intro i
    exact tendsto_integral_endMaskFlux D coord α i (endHamiltonianValue D u (pair i) i)
      (continuous_endHamiltonianValue D u (pair i) i) (hB i) (hMatch i)
      (fun _ ht ↦ tendsto_endHamiltonianValue D u (pair i) i ht)
  have hSum : IntegrableOn (fun w ↦ NativeCompactness.areaDensity form u.toFun w +
      extDeriv α w ![1, Complex.I]) openDisc :=
    (hArea.add hExt).congr_fun (fun _ _ ↦ rfl) isOpen_ball.measurableSet
  refine ⟨hR, ?_⟩
  rw [Polygon.energy, setIntegral_congr_fun isOpen_ball.measurableSet hPoint,
    integral_sub hSum hR, integral_add hArea hExt, hStokes]

end JainFirst.Unconditional.Extraction.EnergyArea
