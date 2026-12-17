module

public import JainFirst.Floer.V4.PairExistence.ChordEndSmoothCoordinates
public import JainFirst.LagrangianBoundaryEnergy
import all JainFirst.Floer.V4.PairExistence.ChordEndCoordinates
import all JainFirst.LagrangianBoundaryEnergy
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The varying symplectic form in the actual straightened strip chart -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M}

local notation "Iᵥ" => 𝓘(ℝ, V)

omit [I.Boundaryless] in
/-- A compact region of the actual straightened chart has a uniform
coercivity constant for its own coordinate symplectic form. The chart
may have a varying pulled-back two-form. -/
theorem exists_stripChart_uniform_taming
    (D : StripData form) (ψ : PartialDiffeomorph I Iᵥ M V ∞)
    {K : Set V} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ c > 0, ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ y ∈ K, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ boundaryChartForm form ψ y
        ![v, chordEndChartStructure D.complexStructure ψ (t, y) v] := by
  let J := chordEndChartStructure D.complexStructure ψ
  let σ := boundaryChartForm form ψ
  have hpos (t : ℝ) (y : V) (hy : y ∈ K) (v : V) (hv : v ≠ 0) :
      0 < σ y ![v, J (t, y) v] := by
    let x := ψ.symm y
    let w := mfderiv Iᵥ I ψ.symm y v
    have hy' := hKψ hy
    have hx : x ∈ ψ.source := ψ.map_target hy'
    have hψx : ψ x = y := ψ.right_inv hy'
    have hread : mfderiv I Iᵥ ψ x w = v :=
      ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hy' v
    have hw : w ≠ 0 := by
      intro h
      rw [h, map_zero] at hread
      exact hv hread.symm
    conv_rhs => rw [← hread, ← hψx]
    rw [show J = chordEndChartStructure D.complexStructure ψ from rfl,
      chordEndChartStructure_mfderiv D.complexStructure ψ t hx,
      boundaryChartForm_apply_mfderiv form ψ hx]
    exact D.tame t x w hw
  let T := Icc (0 : ℝ) 1 ×ˢ K
  let S := T ×ˢ sphere (0 : V) 1
  let f (x : (ℝ × V) × V) := σ x.1.2 ![x.2, J x.1 x.2]
  have hS : IsCompact S := (isCompact_Icc.prod hK).prod (isCompact_sphere _ _)
  have hf : ContinuousOn f S := by
    have hσ := (contDiffOn_boundaryChartForm form ψ).continuousOn.comp
      (continuous_snd.comp continuous_fst).continuousOn
      (show MapsTo (fun x : (ℝ × V) × V ↦ x.1.2) S ψ.target from fun _ hx ↦ hKψ hx.1.2)
    have hJ := ((contDiffOn_chordEndChartStructure D.complexStructure ψ).continuousOn
      ).comp continuous_fst.continuousOn
      (show MapsTo Prod.fst S (univ ×ˢ ψ.target) from fun _ hx ↦ ⟨mem_univ _, hKψ hx.1.2⟩)
    exact continuousOn_applyTwo hσ continuous_snd.continuousOn (hJ.clm_apply continuous_snd.continuousOn)
  have hmin : ∃ c > 0, ∀ x ∈ S, c ≤ f x := by
    by_cases h : S.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn h hf
      have hn : ‖x.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx.2
      have hx₀ : x.2 ≠ 0 := by
        intro h
        rw [h, norm_zero] at hn
        exact zero_ne_one hn
      exact ⟨f x, hpos x.1.1 x.1.2 hx.1.2 x.2 hx₀, fun z hz ↦ hmin hz⟩
    · exact ⟨1, one_pos, fun x hx ↦ (h ⟨x, hx⟩).elim⟩
  obtain ⟨c, hc, hbound⟩ := hmin
  refine ⟨c, hc, fun t ht y hy v ↦ ?_⟩
  change c * ‖v‖ ^ 2 ≤ σ y ![v, J (t, y) v]
  by_cases hv : v = 0
  · subst v
    have hzero : σ y ![0, 0] = 0 := (σ y).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one
    simp [hzero]
  let w := ‖v‖⁻¹ • v
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hnorm.ne']
  have hvw : ‖v‖ • w = v := by simp [w, smul_smul, hnorm.ne']
  have hS' : ((t, y), w) ∈ S := ⟨⟨ht, hy⟩, by simpa only [mem_sphere, dist_zero_right] using hw⟩
  have hEq : σ y ![v, J (t, y) v] = ‖v‖ ^ 2 * f ((t, y), w) := by
    conv_lhs => rw [← hvw, map_smul]
    exact smul_applyTwo (σ y) ‖v‖ w (J (t, y) w)
  rw [hEq, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hbound _ hS') (sq_nonneg _)

end JainFirst.Floer.V4
