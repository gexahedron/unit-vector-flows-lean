module

public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Strips
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Normed.Operator.Surjective

/-! Regularity at the actual central derivative persists in the same chart. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripSectionChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 85000

private theorem eventually_surjective_map {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (hL : Surjective L) :
    ∀ᶠ B : X →L[ℝ] Y in 𝓝 L, Surjective B := by
  obtain ⟨R, hR⟩ := L.exists_nonlinearRightInverse_of_surjective (L.range_eq_top_of_surjective hL)
  have hρ : 0 < ((R.nnNorm : ℝ)⁻¹) := inv_pos.mpr (by exact_mod_cast hR)
  filter_upwards [ball_mem_nhds L hρ] with B hB
  rw [mem_ball, dist_eq_norm] at hB
  exact ContinuousLinearMap.surjective_of_norm_sub_lt_inv_rightInverse L B R hB

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
  (c : StripSectionChart A input output p δ)

local notation "State" => StripW1p δ c.planes p
local notation "Target" => StripLp (E := E) p

/-- The same smooth completed section has Fredholm, surjective derivatives
on an open neighbourhood of a regular centre. -/
theorem exists_open_regular_neighborhood_of_center
    {lower upper : BraneData I M} (hc : c.SectionRealized A input output lower upper)
    (h₀ : (0 : State) ∈ c.region)
    (hFred : (fderiv ℝ c.sectionMap 0).IsFredholm)
    (hSurj : Surjective (fderiv ℝ c.sectionMap 0)) :
    ∃ N : Set State, IsOpen N ∧ 0 ∈ N ∧ N ⊆ c.region ∧
      ∀ b ∈ N, (fderiv ℝ c.sectionMap b).IsFredholm ∧ Surjective (fderiv ℝ c.sectionMap b) := by
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  let D : State → State →L[ℝ] Target := fderiv ℝ c.sectionMap
  let L := D 0
  unfold StripSectionChart.SectionRealized at hc
  obtain ⟨_, _, _, _, hOpen, _, _, hSmooth, _⟩ := hc
  have hDOn : ContinuousOn D c.region := hSmooth.continuousOn_fderiv_of_isOpen hOpen (by simp)
  have hD : ContinuousAt D 0 := (hDOn 0 h₀).continuousAt (hOpen.mem_nhds h₀)
  let good : Set (State →L[ℝ] Target) := {T | T.IsFredholm ∧ Surjective T}
  have hGood : good ∈ 𝓝 L := by
    filter_upwards [hFred.eventually_isFredholm_and_index_eq, eventually_surjective_map L hSurj]
      with T hT hTS
    exact ⟨hT.1, hTS⟩
  have hRegion : D ⁻¹' good ∩ c.region ∈ 𝓝 (0 : State) :=
    inter_mem (hD.preimage_mem_nhds hGood) (hOpen.mem_nhds h₀)
  obtain ⟨N, hSub, hN, hN₀⟩ := _root_.mem_nhds_iff.mp hRegion
  refine ⟨N, hN, hN₀, fun _ h ↦ (hSub h).2, fun b hb ↦ ?_⟩
  exact (hSub hb).1

end JainFirst.NativeInterface.V2.StripSectionChart
