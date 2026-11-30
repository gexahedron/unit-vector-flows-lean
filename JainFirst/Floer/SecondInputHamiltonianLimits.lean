module

public import JainFirst.Floer.SecondInputHamiltonianModel
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Canonical compact agreement for the normalized second-input gauges. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

private theorem secondOffset_contDiffAt {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ oneNodeSecondRootCoordinate z := by
  unfold oneNodeSecondRootCoordinate
  exact (oneNodeRootCoordinate_contDiffAt hz).sub contDiffAt_const

private theorem secondOffset_ne_zero {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    oneNodeSecondRootCoordinate z ≠ 0 := by
  intro h
  rw [secondRootCoordinate_center] at h
  have he : inverseCayley z = (b : ℂ) := sub_eq_zero.mp h
  apply hz.2
  refine ⟨2, ?_⟩
  rw [triangle_puncture_2, realCayley, ← he, cayley_inverseCayley (contour_ne_one hz)]

private theorem componentRegion_eventually_compact (i : Fin 2)
    (seq : ℕ → ℝ) (hr : ∀ k, 0 < seq k) (h₀ : Tendsto seq atTop (𝓝 0))
    {F : Set ℂ} (hF : IsCompact F) (hFS : F ⊆ normalizedTriangle.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, z ∈ secondInputComponentRegion (seq k) (hr k) i := by
  let s : ℕ → ℝ := fun k ↦ secondInputDilation (seq k) (hr k)
  have ht : Tendsto s atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ (secondInputDilation_pos (seq k) (hr k)).le)
      (fun k ↦ secondInputDilation_le_two_mul (seq k) (hr k))
    simpa only [mul_zero] using h₀.const_mul 2
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · have hc : ContinuousOn (fun z ↦ ‖oneNodeSecondRootCoordinate z‖) F :=
      fun _ hz ↦ (secondOffset_contDiffAt (contour_ne_one (hFS hz))).continuousAt.norm.continuousWithinAt
    obtain ⟨δ, hδ, hmin⟩ := hF.exists_forall_le' hc
      (fun z hz ↦ norm_pos_iff.mpr (secondOffset_ne_zero (hFS hz)))
    have hlim : Tendsto (fun k ↦ (2 * oneNodeCayleyGap) * s k) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (2 * oneNodeCayleyGap)
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with k hk z hz
    change z ∈ secondInputRootRegion (seq k) (hr k)
    exact ⟨hFS hz, hk.trans_le (hmin z hz)⟩
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨w, _hw, hmax⟩ := hF.exists_isMaxOn hne (rootCoordinate_norm_continuousOn hFS)
    let B := ‖oneNodeRootCoordinate w‖
    have hlim : Tendsto (fun k ↦ s k * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using ht.mul_const B
    have hsmall : 0 < oneNodeCayleyGap / 8 := by positivity [oneNodeCayleyGap_pos]
    filter_upwards [hlim.eventually (gt_mem_nhds hsmall)] with k hk z hz
    change z ∈ secondInputChildRegion (seq k) (hr k)
    exact ⟨hFS hz, (mul_le_mul_of_nonneg_left (hmax hz) (secondInputDilation_pos _ _).le).trans_lt hk⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The full exact second-input agreement is eventually uniform over compact
component sets and over all target values and source tangents. -/
theorem secondInputParentPolygonData_compact_form (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (i : Fin 2) (seq : ℕ → ℝ) (hr : ∀ k, 0 < seq k) (hr' : ∀ k, seq k < 1 / 2)
    (hs : ∀ k, secondInputDilation (seq k) (hr k) < 1 / 16)
    (h₀ : Tendsto seq atTop (𝓝 0)) {F : Set ℂ} (hF : IsCompact F) (hFS : F ⊆ normalizedTriangle.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, ∀ (x : M) (v : ℂ),
      let g := secondInputComponentGauge (seq k) (hr k) (hr' k) i
      (secondInputParentPolygonData P (secondInputParentLabels X Y) J hJ (seq k) (hr k) (hr' k) (hs k)).hamiltonianForm
        (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z v) =
      (twoInputTrianglePolygonData P (![X, Y] i) J hJ).hamiltonianForm z x v := by
  filter_upwards [componentRegion_eventually_compact i seq hr h₀ hF hFS] with k hk z hz x v
  exact secondInputParentPolygonData_patch_form P X Y hleft hright J hJ (seq k) (hr k) (hr' k)
    (hs k) i (hk z hz) x v

end JainFirst.NativeInterface.V2.CommonOutputSewing
