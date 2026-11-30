module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas

/-! The actual compact-manifold (C^1) seminorm bounds the derivative of every
field pulled back by a smooth feature map on any specified compact window. -/

open Filter Function Set TauCeti TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {E H M F Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {ι : Type*} [Fintype ι] (c : ι → M) (K : ∀ i, Compacts (extChartAt I (c i)).target)

local notation "Field" => C^1⟮I, M; 𝓘(ℝ,F), F⟯
local notation "S" => ContMDiffMap.finiteAtlasSeminorm c K 1 (le_refl _)

variable (hK : ∀ x : M, ∃ i, ∃ hx : x ∈ (extChartAt I (c i)).source,
  (⟨extChartAt I (c i) x, (extChartAt I (c i)).map_source hx⟩ :
      (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

set_option maxHeartbeats 1900000 in
include hK in
private theorem exists_local_pullback_fderiv_bound (g : Q → M) {U : Set Q} (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ,Q) I ∞ g U) {q₀ : Q} (hq₀ : q₀ ∈ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 q₀, ∀ f : Field,
      ‖fderiv ℝ (f ∘ g) q‖ ≤ C * S f := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let x := g q₀
  let φ := extChartAt I x
  let G := φ ∘ g
  have hg₀ := (hg q₀ hq₀).contMDiffAt (hU.mem_nhds hq₀)
  have hG₀ : ContDiffAt ℝ ∞ G q₀ := (contMDiffAt_extChartAt (x := x)).comp q₀ hg₀ |>.contDiffAt
  obtain ⟨C,hC⟩ :=
    ContMDiffMap.exists_norm_iteratedFDeriv_extChartAt_symm_le (F := F) hK x
      (mem_extChartAt_target x) 1 (le_refl (1 : ℕ∞ω)) (m := 1) le_rfl
  have hNear : ∀ᶠ q in 𝓝 q₀, ∀ f : Field,
      ‖fderiv ℝ (fun u ↦ f (φ.symm u)) (G q)‖ ≤ max C 0 * S f := by
    have h := hG₀.continuousAt.tendsto.eventually hC
    filter_upwards [h] with q hq f
    rw [← norm_iteratedFDeriv_one]
    exact (hq f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))
  let B := ‖fderiv ℝ G q₀‖ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hNorm : ∀ᶠ q in 𝓝 q₀, ‖fderiv ℝ G q‖ ≤ B :=
    ((hG₀.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ h ↦ h.le
  have hSource : ∀ᶠ q in 𝓝 q₀, g q ∈ φ.source :=
    hg₀.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source x))
  refine ⟨max C 0 * B,mul_nonneg (le_max_right _ _) hB,?_⟩
  filter_upwards [hNear,hNorm,hSource,hU.mem_nhds hq₀] with q hq hD hS hqU f
  have hgq := (hg q hqU).contMDiffAt (hU.mem_nhds hqU)
  have hGq : ContDiffAt ℝ ∞ G q := by
    have hS' : g q ∈ (chartAt H x).source := by rwa [← extChartAt_source I x]
    exact ((contMDiffAt_extChartAt' (x := x) hS').comp q hgq).contDiffAt
  have hφq : G q ∈ φ.target := φ.map_source hS
  have hfOn : ContDiffOn ℝ 1 (fun u ↦ f (φ.symm u)) φ.target :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hf : DifferentiableAt ℝ (fun u ↦ f (φ.symm u)) (G q) :=
    (hfOn.contDiffAt ((isOpen_extChartAt_target x).mem_nhds hφq)).differentiableAt one_ne_zero
  have hCalc : (f ∘ g) =ᶠ[𝓝 q] (fun u ↦ f (φ.symm u)) ∘ G := by
    filter_upwards [hgq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds hS)] with u hu
    exact congrArg f (φ.left_inv hu).symm
  rw [hCalc.fderiv_eq,fderiv_comp q hf (hGq.differentiableAt (by simp))]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hq f) hD (norm_nonneg _) (mul_nonneg (le_max_right _ _) (apply_nonneg _ _))).trans_eq
      (by ring))

set_option maxHeartbeats 1300000 in
include hK in
/-- A single finite constant bounds the literal pullback differential over every
point of the compact window, uniformly over the entire (C^1) seed space. -/
theorem exists_pullback_fderiv_bound_on_compact (g : Q → M) {U L : Set Q}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    (hg : ContMDiffOn 𝓘(ℝ,Q) I ∞ g U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ L, ∀ f : Field, ‖fderiv ℝ (f ∘ g) q‖ ≤ C * S f := by
  classical
  choose C hC hNear using fun q : L ↦ exists_local_pullback_fderiv_bound (F := F) c K hK g hU hg (hLU q.2)
  let B (q : L) : Set Q := {u | ∀ f : Field, ‖fderiv ℝ (f ∘ g) u‖ ≤ C q * S f}
  have hAll : L ⊆ ⋃ q : L, interior (B q) := fun q hq ↦
    mem_iUnion.2 ⟨⟨q,hq⟩,mem_interior_iff_mem_nhds.2 (hNear ⟨q,hq⟩)⟩
  obtain ⟨s,hs⟩ := hL.elim_finite_subcover (fun q ↦ interior (B q)) (fun _ ↦ isOpen_interior) hAll
  refine ⟨∑ i ∈ s, C i,Finset.sum_nonneg (fun i _ ↦ hC i),fun q hq f ↦ ?_⟩
  obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp (hs hq)
  exact ((interior_subset hqi : q ∈ B i) f).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j) hi) (apply_nonneg _ _))

end JainFirst.Floer.V5.Native

