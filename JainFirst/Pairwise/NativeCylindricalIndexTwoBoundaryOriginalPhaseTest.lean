module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseObservations
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! A normalized physical phase test reads the actual translation of
each retained nonstationary component in its original frame. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 PhaseObservations

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

section Test
variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W)
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame i u.map)

/-- A physical interior bump test for the actual original longitudinal
field of this nonstationary cylindrical level. The integral is one
before inserting any cutoff or weight, in the original component
frame, with no synthetic translation vector. -/
theorem exists_cylindrical_originalPhaseTest (hu : u.Nonstationary) :
    ∃ K : InteriorPhaseTest E,
      (∀ z, 0 ≤ K.cutoff z) ∧
      (∫ z, K.cutoff z * K.covector (cobordismFixedBoundary_longitudinalField u.map F.frame z) ∂ν) = 1 := by
  let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
  have hn : ∃ z ∈ openStrip, ξ z ≠ 0 := by
    by_contra! hNone
    have hEnergy : u.energy = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [openStrip_ae] with z hz
      have h := hNone z hz
      change cobordismFixedBoundary_longitudinalField u.map F.frame z = 0 at h
      rw [cobordismFixedBoundary_longitudinalField_eq_open u.map F.frame hz] at h
      have hV := (F.frame (stripParameter z.1,chordParameter z.2)).symm.injective
        (h.trans (map_zero _).symm)
      rw [u.density_eq_tame_square hz,hV]
      exact SmoothBundleForm.eval₂_zero_left _ _ _
    exact (u.energy_pos_of_nonstationary_hamiltonian hu).ne' hEnergy
  obtain ⟨z,hz,hz₀⟩ := hn
  have hnorm := norm_ne_zero_iff.mpr hz₀
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℝ (ξ z) hnorm
  let g (w : Point) := ℓ (ξ w)
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hg : ContDiffOn ℝ ∞ g openStrip :=
    ℓ.contDiff.comp_contDiffOn ((contDiffOn_cobordismFixedBoundary_longitudinalField i u.map F u.smooth).mono
      (fun _ hw ↦ Ioo_subset_Icc_self hw))
  let U := openStrip ∩ {w | 0 < g w}
  have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage hopen isOpen_Ioi
  have hzU : z ∈ U := by
    refine ⟨hz,?_⟩
    change 0 < ℓ (ξ z)
    rw [hℓ]
    exact norm_pos_iff.mpr hz₀
  obtain ⟨β,hβU,hβc,hβ,hβrange,hβz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hzU)
  have hβnn (w : Point) : 0 ≤ β w := (hβrange (mem_range_self w)).1
  have hprod : ContDiff ℝ ∞ (fun w ↦ β w * g w) :=
    hg.contDiff_smul_of_tsupport_subset hopen hβ.contDiffOn (hβU.trans inter_subset_left)
  let m : ℝ := ∫ w, β w * g w
  have hPos : 0 < m := by
    refine hprod.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hβc.of_isClosed_subset isClosed_closure tsupport_mul_subset_left) (x := z) ?_ ?_
    · intro w
      change (0 : ℝ) ≤ β w * g w
      by_cases hw : w ∈ tsupport β
      · exact mul_nonneg (hβnn w) (hβU hw).2.le
      · rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
    · change β z * ℓ (ξ z) ≠ 0
      rw [hβz,hℓ,one_mul]
      exact hnorm
  refine ⟨⟨β,hβ,hβc,hβU.trans inter_subset_left,m⁻¹ • ℓ⟩,hβnn,?_⟩
  have hInt : (∫ w, β w * g w ∂ν) = m := setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw ↦ by
      have hW : w ∉ tsupport β := fun h ↦ hw (hβU h).1
      rw [image_eq_zero_of_notMem_tsupport hW,zero_mul])
  change (∫ w, β w * (m⁻¹ • ℓ) (ξ w) ∂ν) = 1
  simp only [smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (β _) (m⁻¹)]
  rw [integral_const_mul,show (∫ w, β w * ℓ (ξ w) ∂ν) = m from hInt]
  exact inv_mul_cancel₀ hPos.ne'

end Test

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_originalPhaseTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_originalPhaseTest
