module

public import JainFirst.Floer.ConsecutiveBlockSeedFamily
public import JainFirst.Floer.ConsecutiveBlockSeedV4Limits
import all JainFirst.Floer.ConsecutiveBlockHamiltonianLimits
import all JainFirst.Floer.ConsecutiveBlockSeedCompactModels

/-! The finite effective arity sum has the literal component jets on arbitrary compact sets. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFamilyFloerGeometry η hη (Base)

set_option maxHeartbeats 4200000 in
/-- All effective seed arities use the very same calibrated frame and compact tube. -/
theorem componentHamiltonian_tendsto_of_blockSeedFamily
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
    {ds : ℕ → PolygonDomain (n+1)} {d : PolygonDomain (m+1)}
    {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
    (hφ : V4.ComponentLimit X Y ds d φ π)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (order : ℕ) (v : ℂ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ order
      (fun p : ℂ × E ↦ V4.componentHamiltonian (D) X (ds k) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ order
        (fun p : ℂ × E ↦ V4.componentHamiltonian (D) Y d DiscAutomorphism.refl v p.1 ((extChartAt I x₀).symm p.2))
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  let a := firstFiniteClusterIndex hφ.1 hφ.2.1 0
  let b := firstFiniteClusterIndex hφ.1 hφ.2.1 (Fin.last m)
  have ha : π a.succ = (0 : Fin (m+1)).succ := cluster_firstFiniteClusterIndex _ _ _
  have hb : π b.succ = (Fin.last m).succ := cluster_firstFiniteClusterIndex _ _ _
  have hab : a < b := (firstFiniteClusterIndex_le hφ.1 hφ.2.1 (cluster_lastFiniteClusterIndex _ _ 0)).trans_lt
    (componentLimit_lastFiniteClusterIndex_lt_first hφ (show (0 : Fin (m+1)) < Fin.last m by change 0 < m; omega))
  let g (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
  let u (k : ℕ) (i : Fin (n+1)) := realBoundaryPoint (ComponentCalibration.coordinate d (ds k) a b i)
  let A := Fin (n+1) → ℂ
  let L₀ := componentLimit_projectiveBlockCoreLayout hm hφ
  let u₀ := componentProjectiveMarks d π
  let R := Finset.Icc 2 (max (n+1) (m+1))
  let Index := {r : ℕ // r ∈ R}
  let Q (w : A) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
    componentBlockCovectorModel hm hφ P w z x + ∑ r ∈ R, L₀.seedCovectorModel r (η r) w z x
  have hL : L₀.marks = u₀ := componentLimit_projectiveBlockCoreLayout_marks hm hφ
  have hG := ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb
  have hU := calibratedProjectiveMarks_tendsto hm hφ hab ha hb
  have hn' : 2 ≤ n+1 := by omega
  have hm' : 2 ≤ m+1 := by omega
  refine V4.componentHamiltonian_tendsto_of_parameterized_compact_agreement hm (D) X Y ds d g φ π hφ hG hU
    Q ?_ ?_ ?_ x₀ K hK hKS order v
  · intro F hF hFs
    obtain ⟨ε₀,hε₀,hSmooth₀⟩ := componentBlockCovectorModel_compact_smooth hm hφ P F hF hFs
    have hEach (r : Index) :=
      L₀.seedCovectorModel_compact_smooth r.val (componentLimit_projectiveSeedRegular hm hφ) (η r.val) (hη r.val) F hF hFs
    choose ε hε hSmooth using hEach
    have hAll : ∀ᶠ w in 𝓝 u₀, ∀ r : Index, w ∈ Metric.closedBall L₀.marks (ε r) :=
      eventually_all.2 fun r ↦ by rw [hL]; exact Metric.closedBall_mem_nhds _ (hε r)
    obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hAll
    let e := min ε₀ (δ / 2)
    have he : 0 < e := lt_min hε₀ (half_pos hδ)
    have he₀ : closedBall u₀ e ⊆ closedBall u₀ ε₀ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _)
    have he' (r : Index) : closedBall u₀ e ⊆ closedBall L₀.marks (ε r) := by
      intro w hw
      exact hBall (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right ε₀ _) (half_lt_self hδ)) hw) r
    refine ⟨e,he,fun t ↦ ?_⟩
    simp only [Q,add_apply,sum_apply]
    refine ((hSmooth₀ t).mono (prod_mono he₀ Subset.rfl)).add ?_
    apply contMDiffOn_finsetSum
    intro r hr
    exact (hSmooth (⟨r,hr⟩ : Index) t).mono (prod_mono (he' ⟨r,hr⟩) Subset.rfl)
  · intro z hz x
    dsimp only [Q]
    rw [componentBlockCovectorModel_limit hm hφ P hz x,blockSeedFamilyFloerGeometry_form η hη (Base),
      blockFloerGeometry_form d hm' P Y J hJ degree hz x,
      blockSeedFamilyHamiltonian_eq_sum η d z x (Nat.le_max_right _ _)]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    change L₀.seedCovectorModel r (η r) u₀ z x = blockSeedHamiltonian r (η r) d z x
    rw [← hL]
    exact L₀.seedCovectorModel_limit r (componentLimit_projectiveSeedSelector_layout hm hφ r) (η r) hz x
  · intro F hF hFs
    have hEach := eventually_all.2 (fun r : Index ↦ seedCovectorModel_eventually_pullback hm hφ r.val (η r.val) hab ha hb hF hFs)
    filter_upwards [componentBlockCovectorModel_eventually_pullback hm hφ P hab ha hb hF hFs,hEach] with k hk hSeeds z hz x w
    have hp := (hk z hz).1
    have hBase := congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K w) ((hk z hz).2 x)
    unfold V4.componentHamiltonian
    rw [← PolygonData.hamiltonianForm_apply,blockSeedFamilyFloerGeometry_form η hη (Base),
      blockFloerGeometry_form (ds k) hn' P X J hJ degree hp x,
      blockSeedFamilyHamiltonian_eq_sum η (ds k) ((g k).toFun z) x (Nat.le_max_left _ _)]
    simp only [Q,add_apply,sum_apply]
    refine congrArg₂ (·+·) hBase (Finset.sum_congr rfl fun r hr ↦ ?_)
    simpa only [ContinuousLinearMap.comp_apply] using
      congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K w) (((hSeeds (⟨r,hr⟩ : Index)) z hz).2 x)

end JainFirst.NativeInterface.V2
