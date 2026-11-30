module

public import JainFirst.NativeInterface.PolygonCompactNormComparison
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The original cylindrical polygon measure has positive finite density
at every interior point. This is the exact density transfer used by the
weak adjoint and its local Hamiltonian tests. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {S : SobolevData}

theorem polygonMeasure_eq_withDensity_disc (S : SobolevData) :
    S.measure = ((volume : Measure ℂ).restrict Floer.openDisc).withDensity S.density :=
  restrict_withDensity isOpen_ball.measurableSet _

theorem polygonMeasure_density_lt_top_ae (hS : S.Valid d) :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc, S.density w < ⊤ := by
  filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet :
    MeasurableSet Floer.openDisc)] with w hw
  exact (hS.2.2.2.2.2 w (DiscBoundaryExpansion.openDisc_subset_surface d hw)).2.2.1

/-- The actual cylindrical area is σ-finite, even though it may have infinite total mass. -/
theorem sigmaFinite_polygonMeasure (hS : S.Valid d) : SigmaFinite S.measure := by
  rw [polygonMeasure_eq_withDensity_disc]
  exact SigmaFinite.withDensity_of_ne_top
    ((polygonMeasure_density_lt_top_ae hS).mono fun _ hw ↦ hw.ne)

theorem polygonMeasure_absolutelyContinuous_disc (S : SobolevData) :
    S.measure ≪ (volume : Measure ℂ).restrict Floer.openDisc := by
  rw [polygonMeasure_eq_withDensity_disc]
  exact withDensity_absolutelyContinuous _ _

theorem polygonVolume_absolutelyContinuous (hS : S.Valid d) :
    (volume : Measure ℂ).restrict Floer.openDisc ≪ S.measure := by
  rw [polygonMeasure_eq_withDensity_disc]
  apply withDensity_absolutelyContinuous' hS.2.2.2.2.1.aemeasurable
  filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet :
    MeasurableSet Floer.openDisc)] with w hw
  exact (hS.2.2.2.2.2 w (DiscBoundaryExpansion.openDisc_subset_surface d hw)).2.1.ne'

/-- Every nonempty open set of the actual disc interior has positive cylindrical area. -/
theorem polygonMeasure_pos_of_open (hS : S.Valid d) {U : Set ℂ}
    (hU : IsOpen U) (hUne : U.Nonempty) (hUd : U ⊆ Floer.openDisc) :
    0 < S.measure U := by
  by_contra! h
  have hs : S.measure U = 0 := le_antisymm h bot_le
  have hz := polygonVolume_absolutelyContinuous hS hs
  rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.2 hUd] at hz
  exact (hU.measure_ne_zero (volume : Measure ℂ) hUne) hz

/-- Exact transformation of the original weighted polygon integral to the
ordinary interior measure, with the positive native density retained. -/
theorem integral_polygonMeasure_eq (hS : S.Valid d) (f : ℂ → ℝ) :
    (∫ z, f z ∂S.measure) = ∫ z in Floer.openDisc, (S.density z).toReal * f z := by
  rw [polygonMeasure_eq_withDensity_disc, integral_withDensity_eq_integral_toReal_smul
    hS.2.2.2.2.1 (polygonMeasure_density_lt_top_ae hS)]
  simp only [smul_eq_mul]

variable {V : Type*} [NormedAddCommGroup V]

/-- An original weighted (L^p) field is locally (L^p) in the literal
physical disc coordinates. No uniform density bound is needed at punctures. -/
theorem memLp_polygonMeasure_memLpLoc (hS : S.Valid d) {f : ℂ → V} {p : ℝ≥0∞}
    (h : MemLp f p S.measure) :
    MemLpLoc p Floer.openDisc f := by
  apply memLpLoc_iff.2
  intro K hKd hK
  obtain ⟨C, hC, hcmp⟩ := exists_polygonCompact_measureComparison hS hK
    (hKd.trans (DiscBoundaryExpansion.openDisc_subset_surface d))
  apply h.of_measure_le_smul hC
  calc
    (volume : Measure ℂ).restrict K = ((volume : Measure ℂ).restrict Floer.openDisc).restrict K := by
      rw [Measure.restrict_restrict hK.isClosed.measurableSet, inter_eq_left.2 hKd]
    _ ≤ C • S.measure.restrict K := hcmp
    _ ≤ C • S.measure := by
      intro A
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self A) _

end JainFirst.NativeInterface
