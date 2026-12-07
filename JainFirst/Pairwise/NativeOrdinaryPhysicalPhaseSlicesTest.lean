module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAmbient
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationField
public import JainFirst.StripCompactnessHamiltonianEnergy
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! Choose the test once, on a fixed interior component neighbourhood.
Its normalization is against the actual longitudinal field measured in
the fixed physical tubular coordinate, not a surrogate model vector. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2
open TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)

/-- A nonzero true model reading of a longitudinal tangent admits one
normalized compact smooth covector supported in any fixed open interior
neighbourhood on which that field is smooth. -/
theorem exists_normalized_componentPhaseTest
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {U : Set Point} (hU : IsOpen U) (hUi : U ⊆ Floer.openStrip)
    (hf : ContDiffOn ℝ ∞ f U) {z : Point} (hz : z ∈ U) (hn : f z ≠ 0) :
    ∃ K : InteriorPhaseTest E, tsupport K.cutoff ⊆ U ∧
      (∀ w, 0 ≤ K.cutoff w) ∧ (∫ w, K.cutoff w * K.covector (f w)) = 1 := by
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℝ (f z) (norm_ne_zero_iff.mpr hn)
  let g : Point → ℝ := fun w ↦ ℓ (f w)
  have hg : ContDiffOn ℝ ∞ g U := ℓ.contDiff.comp_contDiffOn hf
  let O := U ∩ {w | 0 < g w}
  have hO : IsOpen O := hg.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hzO : z ∈ O := by
    refine ⟨hz,?_⟩
    change 0 < ℓ (f z)
    rw [hℓ]
    exact norm_pos_iff.mpr hn
  obtain ⟨β,hβO,hβc,hβ,hβrange,hβz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hO.mem_nhds hzO)
  have hβnn (w : Point) : 0 ≤ β w := (hβrange (mem_range_self w)).1
  have hprod : ContDiff ℝ ∞ (fun w ↦ β w * g w) :=
    hg.contDiff_smul_of_tsupport_subset hU hβ.contDiffOn (hβO.trans inter_subset_left)
  let m : ℝ := ∫ w, β w * g w
  have hm : 0 < m := by
    refine hprod.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hβc.of_isClosed_subset isClosed_closure tsupport_mul_subset_left) (x := z) ?_ ?_
    · intro w
      by_cases hw : w ∈ tsupport β
      · exact mul_nonneg (hβnn w) (hβO hw).2.le
      · change 0 ≤ β w * g w
        rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
    · change β z * ℓ (f z) ≠ 0
      rw [hβz,hℓ,one_mul]
      exact norm_ne_zero_iff.mpr hn
  refine ⟨⟨β,hβ,hβc,(hβO.trans inter_subset_left).trans hUi,m⁻¹ • ℓ⟩,
    hβO.trans inter_subset_left,hβnn,?_⟩
  simp only [smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (β _) (m⁻¹)]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hm.ne'

/-- The nonstationarity premise supplies a genuinely nonzero physical
longitudinal derivative at an interior point for every ordinary stage,
including the base. No fixed weighted orbit is assumed. -/
theorem exists_component_longitudinal_ne_zero
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {i o : mixedStageChord G A s} (u : Strip A i o) (hu : u.Nonstationary) :
    ∃ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ,Point) (sphereProductModel (Dart E)) (stripMap u.map) z (1,0) ≠ 0 := by
  by_contra! hnone
  have he : u.energy = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    rw [u.density_eq_tame_square hz,hnone z hz]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  exact (u.energy_pos_of_nonstationary_hamiltonian hu).ne' he

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_component_longitudinal_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_component_longitudinal_ne_zero
