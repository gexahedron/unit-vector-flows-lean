module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlowCoordinates
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-! The actual patched flow has the same stable and unstable projective flags. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private theorem coordinateLine_affineOpen (k : Fin 4) : coordinateLine k ∈ affineOpen k := by
  simp [coordinateLine]

private theorem pivot_of_tendsto {F : Filter ℝ} [NeBot F] {k : Fin 4} {q : ProjectiveTrine}
    (h : Tendsto (fun t : ℝ ↦ adaptiveFlow t q) F (𝓝 (coordinateLine k))) :
    q ∈ affineOpen k := by
  obtain ⟨t, ht⟩ := (h.eventually ((isOpen_affineOpen k).mem_nhds (coordinateLine_affineOpen k))).exists
  exact (adaptiveFlow_affineOpen k q t).1 ht

private theorem coordinate_square_tendsto_zero {F : Filter ℝ} {k : Fin 4} {q : ProjectiveTrine}
    (h : Tendsto (fun t : ℝ ↦ adaptiveFlow t q) F (𝓝 (coordinateLine k))) (j : Fin 3) :
    Tendsto (fun t : ℝ ↦ (affineChart k (adaptiveFlow t q) j) ^ 2) F (𝓝 0) := by
  have hc : ContinuousAt (affineChart (K := ℝ) k) (coordinateLine k) :=
    (continuousOn_affineChart k).continuousAt
      ((isOpen_affineOpen k).mem_nhds (coordinateLine_affineOpen k))
  have hd := ((continuous_apply j).continuousAt.comp hc).pow 2
  have he := hd.tendsto.comp h
  simpa [comp_def, coordinateLine, affineChart_mk_single] using he

private theorem stable_flag_of_limit {k : Fin 4} {q : ProjectiveTrine}
    (h : Tendsto (fun t : ℝ ↦ adaptiveFlow t q) atTop (𝓝 (coordinateLine k))) :
    q ∈ affineOpen k ∧ ∀ i : Fin 4, i < k → q ∉ affineOpen i := by
  have hk := pivot_of_tendsto h
  refine ⟨hk, fun i hi hmem ↦ ?_⟩
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_lt hi)
  have hne : affineChart k q j ≠ 0 := by
    intro hz
    exact (affineChart_zero_iff_not_mem_affineOpen k hk j).1 hz (hj.symm ▸ hmem)
  have hmono : Monotone (fun t : ℝ ↦ (affineChart k (adaptiveFlow t q) j) ^ 2) :=
    adaptiveFlow_square_mono k q hk j (hj.symm ▸ hi.le)
  have hlim := coordinate_square_tendsto_zero h j
  have hle : (affineChart k q j) ^ 2 ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Flow.map_zero_apply] using hmono ht
  exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)

private theorem unstable_flag_of_limit {k : Fin 4} {q : ProjectiveTrine}
    (h : Tendsto (fun t : ℝ ↦ adaptiveFlow t q) atBot (𝓝 (coordinateLine k))) :
    q ∈ affineOpen k ∧ ∀ i : Fin 4, k < i → q ∉ affineOpen i := by
  have hk := pivot_of_tendsto h
  refine ⟨hk, fun i hi hmem ↦ ?_⟩
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_lt hi).symm
  have hne : affineChart k q j ≠ 0 := by
    intro hz
    exact (affineChart_zero_iff_not_mem_affineOpen k hk j).1 hz (hj.symm ▸ hmem)
  have hanti : Antitone (fun t : ℝ ↦ (affineChart k (adaptiveFlow t q) j) ^ 2) :=
    adaptiveFlow_square_anti k q hk j (hj.symm ▸ hi.le)
  have hlim := coordinate_square_tendsto_zero h j
  have hle : (affineChart k q j) ^ 2 ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    simpa only [Flow.map_zero_apply] using hanti ht
  exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)

theorem adaptiveFlow_stable_flags (k : Fin 4) (q : ProjectiveTrine) :
    q ∈ adaptiveFlow.stableSet (coordinateLine k) ↔
      q ∈ affineOpen k ∧ ∀ i : Fin 4, i < k → q ∉ affineOpen i := by
  rw [Flow.mem_stableSet]
  refine ⟨stable_flag_of_limit, fun h ↦ ?_⟩
  obtain ⟨x, hx, ht⟩ := adaptiveField_adapted.exists_tendsto_atTop rp3_isMorse q
  have hx' := mem_criticalPoints_iff_mfderiv_eq_zero.2 hx
  rw [rp3_criticalPoints] at hx'
  obtain ⟨j, rfl⟩ := hx'
  have hj := stable_flag_of_limit ht
  have he : j = k := le_antisymm
    (le_of_not_gt (fun hkj ↦ hj.2 k hkj h.1))
    (le_of_not_gt (fun hjk ↦ h.2 j hjk hj.1))
  simpa only [he, adaptiveFlow] using ht

theorem adaptiveFlow_unstable_flags (k : Fin 4) (q : ProjectiveTrine) :
    q ∈ adaptiveFlow.unstableSet (coordinateLine k) ↔
      q ∈ affineOpen k ∧ ∀ i : Fin 4, k < i → q ∉ affineOpen i := by
  rw [Flow.mem_unstableSet]
  refine ⟨unstable_flag_of_limit, fun h ↦ ?_⟩
  obtain ⟨x, hx, ht⟩ := adaptiveField_adapted.exists_tendsto_atBot rp3_isMorse q
  have hx' := mem_criticalPoints_iff_mfderiv_eq_zero.2 hx
  rw [rp3_criticalPoints] at hx'
  obtain ⟨j, rfl⟩ := hx'
  have hj := unstable_flag_of_limit ht
  have he : j = k := le_antisymm
    (le_of_not_gt (fun hkj ↦ h.2 j hkj hj.1))
    (le_of_not_gt (fun hjk ↦ hj.2 k hjk h.1))
  simpa only [he, adaptiveFlow] using ht

theorem adaptiveFlow_same_stable (k : Fin 4) (q : ProjectiveTrine) :
    q ∈ adaptiveFlow.stableSet (coordinateLine k) ↔
      q ∈ rp3SymmetricField_adapted.flow.stableSet (coordinateLine k) :=
  (adaptiveFlow_stable_flags k q).trans (rp3SymmetricField_mem_stableSet_iff k q).symm

theorem adaptiveFlow_same_unstable (k : Fin 4) (q : ProjectiveTrine) :
    q ∈ adaptiveFlow.unstableSet (coordinateLine k) ↔
      q ∈ rp3SymmetricField_adapted.flow.unstableSet (coordinateLine k) :=
  (adaptiveFlow_unstable_flags k q).trans (rp3SymmetricField_mem_unstableSet_iff k q).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
