module

public import JainFirst.Floer.ConsecutiveBlockSeedDirections
public import JainFirst.NativeInterface.PolygonWeightedWindow
public import JainFirst.NativeInterface.PolygonMeasureDensity
import all JainFirst.Floer.ConsecutiveBlockSeedCovectors

/-! The isolated polygon core is a finite positive window in the actual
weighted target, and the exact variation uses the original first source slot. -/

open Complex Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

theorem exists_compact_blockSeedFreeRegion :
    ∃ K : Set ℂ, IsCompact K ∧ blockSeedFreeRegion d hn ⊆ K ∧ K ⊆ openDisc := by
  let U := closedBall Complex.I (1/16)
  let g := blockCoreParameterization d hn
  have hζ (ζ : ℂ) (hz : ζ ∈ U) : 0 < ζ.im := by
    have hN : ‖ζ - Complex.I‖ ≤ 1/16 := by simpa only [U,mem_closedBall,dist_eq_norm] using hz
    have h := (abs_im_le_norm (ζ - Complex.I)).trans hN
    rw [sub_im,I_im] at h
    linarith [(abs_le.mp h).1]
  exact ⟨g '' U,(isCompact_closedBall Complex.I (1 / 16)).image_of_continuousOn
    (fun ζ hz ↦ (blockCoreParameterization_contDiffAt d hn (hζ ζ hz)).continuousAt.continuousWithinAt),
    image_mono ball_subset_closedBall,
    image_subset_iff.mpr (fun ζ hz ↦ blockCoreParameterization_mem_openDisc d hn (hζ ζ hz))⟩

theorem polygonMeasure_blockSeedFreeRegion_lt_top {S : SobolevData} (hS : S.Valid d) :
    S.measure (blockSeedFreeRegion d hn) < ⊤ := by
  obtain ⟨K,hK,hUK,hKD⟩ := exists_compact_blockSeedFreeRegion d hn
  exact (measure_mono hUK).trans_lt
    (polygonMeasure_lt_top_of_compact hS hK (hKD.trans (DiscBoundaryExpansion.openDisc_subset_surface d)))

theorem polygonMeasure_pos_on_blockSeedFreeRegion {S : SobolevData} (hS : S.Valid d)
    {W : Set ℂ} (hW : W ⊆ blockSeedFreeRegion d hn) (hOpen : IsOpen W) (hNe : W.Nonempty) :
    0 < S.measure W :=
  polygonMeasure_pos_of_open hS hOpen hNe (hW.trans (blockSeedFreeRegion_subset_openDisc d hn))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

/-- On the fixed physical polygon, the selected variation prescribes precisely the transverse
Hamiltonian and leaves the original first cylindrical slot unchanged. -/
theorem exists_blockSeedHamiltonian_eq_weightedSlots {S : SobolevData} (hS : S.Valid d)
    (H : ℂ → M → ℝ)
    (hH : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (uncurry H))
    (hSupport : tsupport (uncurry H) ⊆ blockSeedFreeRegion d hn ×ˢ (univ : Set M)) :
    ∃ η : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v)) ∧
      ∀ z ∈ d.surface, ∀ x,
        blockSeedHamiltonian n η d z x (S.first z) = 0 ∧
        blockSeedHamiltonian n η d z x (Complex.I * S.first z) = H z x := by
  obtain ⟨η,hη,h⟩ := exists_blockSeedHamiltonian_eq_transverse d hn S.first
    (hS.1.mono (DiscBoundaryExpansion.openDisc_subset_surface d))
    (fun z hz ↦ S.first_ne_zero_of_valid hS
      (DiscBoundaryExpansion.openDisc_subset_surface d (blockSeedFreeRegion_subset_openDisc d hn hz))) H hH hSupport
  refine ⟨η,hη,fun z hz x ↦ ⟨?_,?_⟩⟩
  · rw [h z hz x,sourceTransverseCovector_longitudinal,zero_mul]
  · rw [h z hz x,sourceTransverseCovector_transverse (S.first_ne_zero_of_valid hS hz),one_mul]

end JainFirst.NativeInterface.V2

