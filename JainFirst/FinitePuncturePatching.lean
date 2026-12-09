module

public import JainFirst.CompactnessPunctureLimit
import all JainFirst.StripCompactnessRescaling

/-! # Simultaneous extension at a finite set of actual punctures -/

public noncomputable section

open Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Isolated point fillings patch on the same source. The original map
agrees everywhere off the finite set, and each new value retains its
specified target condition. -/
theorem exists_smoothFill_finset
    {S : Set ℂ} (Z : Finset ℂ) {u : ℂ → M} (L : ℂ → Set M)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (S \ (Z : Set ℂ)))
    (hlocal : ∀ z ∈ Z, ∃ q ∈ L z, ∃ r > 0,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Function.update u z q) (S ∩ ball z r)) :
    ∃ v : ℂ → M, EqOn v u (Z : Set ℂ)ᶜ ∧ ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v S ∧
      ∀ z ∈ Z, v z ∈ L z := by
  classical
  choose q hq r hr hsm using hlocal
  let v (z : ℂ) := if hz : z ∈ Z then q z hz else u z
  have haway : EqOn v u (Z : Set ℂ)ᶜ := fun _ hz ↦ dite_eq_right hz
  refine ⟨v, haway, ?_, fun z hz ↦ by simpa only [v, dite_eq_left hz] using hq z hz⟩
  intro z hz
  by_cases hzZ : z ∈ Z
  · let U := (Z.erase z : Set ℂ)ᶜ ∩ ball z (r z hzZ)
    have hU : IsOpen U := (Z.erase z).finite_toSet.isClosed.isOpen_compl.inter isOpen_ball
    have hzU : z ∈ U := ⟨by simp, mem_ball_self (hr z hzZ)⟩
    have heq : EqOn v (Function.update u z (q z hzZ)) (S ∩ U) := by
      intro w hw
      by_cases hwz : w = z
      · subst w
        simp [v, hzZ]
      have hwZ : w ∉ Z := fun hh ↦ hw.2.1 (Finset.mem_erase.2 ⟨hwz, hh⟩)
      rw [haway hwZ, Function.update_of_ne hwz]
    have h := ((hsm z hzZ).mono (show S ∩ U ⊆ S ∩ ball z (r z hzZ) from
      fun _ hw ↦ ⟨hw.1, hw.2.2⟩)).congr heq
    exact (h z ⟨hz, hzU⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)))
  · have h := (hu.congr (haway.mono fun _ hw ↦ hw.2)) z ⟨hz, hzZ⟩
    exact h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hzZ)))

end JainFirst.Floer
