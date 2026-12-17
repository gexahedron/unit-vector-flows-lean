module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalGraphEnergy
public import JainFirst.StableExtraction2Area
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Finite original continuation energy implies finite area of the literal
source graph on punctured interior windows. No removable value is used. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

omit [FiniteDimensional ℝ E] in
/-- Complex source notation does not change the area of the original
real-coordinate graph. -/
theorem interior_graph_area_complex {Ω : SmoothTwoForm IG (R2 × M)}
    {v : R2 → M} {z : ℂ} (hv : MDifferentiableAt IR I v (L z)) :
    boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ z =
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fixedPhysicalGraph v) (L z) := by
  have hg : MDifferentiableAt IR IG (fixedPhysicalGraph v) (L z) :=
    mdifferentiableAt_id.prodMk hv
  have hL : MDifferentiableAt IC IR L z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp)
  have hd (a : ℂ) : mfderiv IC IG (fixedPhysicalGraph v ∘ L) z a =
      mfderiv IR IG (fixedPhysicalGraph v) (L z) (L a) := by
    rw [mfderiv_comp z hg hL,mfderiv_eq_fderiv,Complex.equivRealProdCLM.fderiv]
    rfl
  rw [boundaryAreaDensity,mfderivWithin_univ,SmoothTwoForm.floerEnergyDensity_zero,hd,hd]
  rfl

/-- Any smooth graph two-form has integrable area on the punctured disc
when the original native continuation density is integrable. Both signs
of the form are bounded by the same nonnegative native energy. -/
theorem interior_graph_area_integrable
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (Ω : SmoothTwoForm IG (R2 × M))
    {v : R2 → M} {z₀ : ℂ} {r : ℝ}
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hWA : MapsTo L (ball z₀ r \ {z₀}) A)
    (hv : ContMDiffOn IR I 3 v (L '' (ball z₀ r \ {z₀})))
    (hEq : ∀ q ∈ L '' (ball z₀ r \ {z₀}), LocalContinuationEquation D v q)
    (hvK : MapsTo v (L '' (ball z₀ r \ {z₀})) K)
    (hInt : IntegrableOn (localContinuationDensity D v) (L '' (ball z₀ r \ {z₀}))) :
    IntegrableOn (boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ) (ball z₀ r \ {z₀}) := by
  let S := ball z₀ r \ {z₀}
  have hS : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hRS : IsOpen (L '' S) := Complex.equivRealProdCLM.toHomeomorph.isOpenMap S hS
  have hvD (z : ℂ) (hz : z ∈ S) : MDifferentiableAt IR I v (L z) :=
    (hv.contMDiffAt (hRS.mem_nhds ⟨z,hz,rfl⟩)).mdifferentiableAt (by norm_num)
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hw : ContMDiffOn IC IG 3 (fixedPhysicalGraph v ∘ L) S :=
    ((contMDiff_id.contMDiffOn.prodMk hv).comp (hL.of_le (by simp)).contMDiffOn
      (fun z hz ↦ ⟨z,hz,rfl⟩))
  have hc : ContinuousOn (boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ) S := by
    refine (StableExtraction.continuousOn_boundaryAreaDensity Ω hS.uniqueDiffOn (hw.of_le (by norm_num))).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hS.mem_nhds hz)]
  have hpre : L ⁻¹' (L '' S) = S := Complex.equivRealProdCLM.injective.preimage_image S
  have hInt' : IntegrableOn (localContinuationDensity D v ∘ L) S := by
    rw [← hpre]
    exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding).2 hInt
  obtain ⟨Cp,hCp,hp⟩ := exists_local_gauged_graph_area_le (Diffeomorph.refl IG (R2 × M) ∞) hf D Ω hA hK
  obtain ⟨Cn,hCn,hn⟩ := exists_local_gauged_graph_area_le (Diffeomorph.refl IG (R2 × M) ∞) hf D (-Ω) hA hK
  have hFin : volume S ≠ (⊤ : ENNReal) := ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono sdiff_subset)
  have hb : IntegrableOn (fun z ↦ (max Cp Cn) * (1 + localContinuationDensity D v (L z))) S :=
    ((integrableOn_const hFin).add hInt').const_mul _
  refine hb.mono' (hc.aestronglyMeasurable hS.measurableSet) ?_
  filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
  have hEqz := hEq (L z) ⟨z,hz,rfl⟩
  have hpz := hp (hvD z hz) hEqz (hWA hz) (hvK ⟨z,hz,rfl⟩)
  have hnz := hn (hvD z hz) hEqz (hWA hz) (hvK ⟨z,hz,rfl⟩)
  have hOne : 0 ≤ 1 + localContinuationDensity D v (L z) :=
    (localContinuationDensity_nonneg hEqz).trans (by linarith)
  rw [Real.norm_eq_abs,interior_graph_area_complex (hvD z hz)]
  apply abs_le.mpr
  constructor
  · have hm := mul_le_mul_of_nonneg_right (le_max_right Cp Cn) hOne
    have hneg : (-Ω).floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fixedPhysicalGraph v) (L z) =
        - Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fixedPhysicalGraph v) (L z) := by
      rw [SmoothTwoForm.floerEnergyDensity_zero,SmoothTwoForm.floerEnergyDensity_zero]
      exact SmoothBundleForm.eval₂_neg _ _ _ _
    change (-Ω).floerEnergyDensity _ _ (fixedPhysicalGraph v) (L z) ≤ _ at hnz
    rw [hneg] at hnz
    linarith
  · change Ω.floerEnergyDensity _ _ (fixedPhysicalGraph v) (L z) ≤ _ at hpz
    exact hpz.trans (mul_le_mul_of_nonneg_right (le_max_left Cp Cn) hOne)

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.interior_graph_area_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.interior_graph_area_complex

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.interior_graph_area_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.interior_graph_area_integrable
