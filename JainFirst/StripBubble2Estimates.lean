module

public import JainFirst.StripBubble2Native
import all JainFirst.StripBubble2Native
import all TauCeti.Geometry.Symplectic.Floer.Chart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Native chart energy comparison, uniformly along the infinite strip

On a compact target coordinate window the actual strip energy controls the
length derivative. The constant depends on the compact time interval and target
window, and is independent of the length coordinate, the strip and its energy.
The Hamiltonian is arbitrary: its source one-form has no length component.
-/

public noncomputable section

open Bundle ContinuousLinearMap Function Manifold Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

omit [I.Boundaryless] in
/-- The native intrinsic coordinate field is the jointly smooth time-family
field, with the irrelevant length coordinate discarded. -/
theorem StripData.domainStructure_inChart (D : StripData form) (p : M) (z : ℝ × ℝ)
    (y : E) :
    TauCeti.Floer.almostComplexInChartAt I p D.domainStructure (z, y) =
      D.complexStructure.inChart (0, p) (z.2, y) := by
  rw [ContMDiffAlmostComplexStructureFamily.inChart_mk,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    ContMDiffAlmostComplexStructure.inChart_def]
  rfl

/-- Native strip energy uniformly controls chart length derivatives on a compact
target window. There is no length cutoff, no additive source-area error, and no
assumption that the Hamiltonian vanishes or preserves either boundary brane. -/
theorem exists_uniform_native_chart_energy_bound (D : StripData form) (p : M)
    {K : Set E} (hK : IsCompact K) (hKp : K ⊆ (extChartAt I p).target) :
    ∃ C > 0, ∀ {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}
      (u : Strip D input output) (z : ℝ × ℝ), z ∈ openStrip →
      stripMap u.map z ∈ (extChartAt I p).source →
      extChartAt I p (stripMap u.map z) ∈ K →
      ‖fderiv ℝ (extChartAt I p ∘ stripMap u.map) z stdComplexLineReal‖ ^ 2 ≤
        C * stripDensity D u.map z := by
  let χ := extChartAt I p
  let T := trivializationAt E (TangentSpace I) p
  let J := D.complexStructure.inChart (0, p)
  let b : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun q ↦
    ((compL ℝ E E ℝ).flip (J q)).comp
      (ContinuousAlternatingMap.flatL ℝ E ℝ
        (RoughForm.inChartAt (form : RoughForm I M ℝ 2) p q.2))
  have hb (q : ℝ × E) (a : E) : b q a a =
      RoughForm.inChartAt (form : RoughForm I M ℝ 2) p q.2 ![a, J q a] := by
    simp only [b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply,
      ContinuousAlternatingMap.flatL_apply_apply]
  have hJ : ContinuousOn J (Icc (0 : ℝ) 1 ×ˢ K) :=
    (StripCompactness.contDiffOn_native_structure_inChart D p).continuousOn.mono
      (prod_mono (subset_univ _) hKp)
  have hbc : ContinuousOn b (Icc (0 : ℝ) 1 ×ˢ K) :=
    ((compL ℝ E E ℝ).flip.continuous.comp_continuousOn hJ).clm_comp
      ((ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.comp_continuousOn
        ((form.isSmoothForm.continuousOn_inChartAt p).comp continuousOn_snd
          (fun q hq ↦ hKp hq.2)))
  have hbase {y : E} (hy : y ∈ χ.target) : χ.symm y ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using
      χ.map_target hy
  have hpos (q : ℝ × E) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ K) (a : E) (ha : a ≠ 0) :
      0 < b q a a := by
    have hta : T.symmL ℝ (χ.symm q.2) a ≠ 0 := by
      intro hzero
      apply ha
      rw [← Trivialization.continuousLinearMapAt_symmL (R := ℝ) T (hbase (hKp hq.2)) a,
        hzero, map_zero]
    rw [hb, show J q = TauCeti.Floer.almostComplexInChartAt I p D.domainStructure
      ((0, q.1), q.2) from (D.domainStructure_inChart p (0, q.1) q.2).symm,
      form.inChartAt_apply_almostComplexInChartAt (hKp hq.2)]
    exact D.tame q.1 (χ.symm q.2) _ hta
  obtain ⟨c, hc, hcoerce⟩ := (isCompact_Icc.prod hK).exists_pos_forall_mul_norm_sq_le hbc hpos
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  intro L₀ L₁ input output u z hz hchart huK
  have hdu := ((u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have he := form.floerEnergyDensity_eq_inChartAt hdu hchart (u.intrinsic_equation hz)
  have hXs : form.hamiltonianVectorFieldInChartAt p (fun _ _ ↦ 0)
      (z, χ (stripMap u.map z)) = 0 := by
    rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  rw [hXs, sub_zero, D.domainStructure_inChart p] at he
  have h := hcoerce (z.2, χ (stripMap u.map z)) ⟨Ioo_subset_Icc_self hz, huK⟩
    (fderiv ℝ (χ ∘ stripMap u.map) z stdComplexLineReal)
  rw [hb, ← he, ← u.density_eq_intrinsic_floerEnergyDensity] at h
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  simpa only [mul_comm] using h

end JainFirst.Floer
