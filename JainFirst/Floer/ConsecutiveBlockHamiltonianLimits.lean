module

public import JainFirst.Floer.ParameterizedHamiltonianGaugeTransport
public import JainFirst.Floer.ConsecutiveBlockCalibratedMasks
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
public import JainFirst.NativeInterface.V2.SingleComponentCompactGeometry
import all JainFirst.Floer.ProjectiveBlockHamiltonianModel
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.V4.Coherence
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel

/-! Every actual marked component limit transports the same selected block Hamiltonian. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → PolygonDomain (n+1)} {d : PolygonDomain (m+1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "A" => Fin (n+1) → ℂ
local notation "u₀" => componentProjectiveMarks d π
local notation "W" => outputHalfPlaneCoordinate d
local notation "layout" => componentLimit_blockLayout hm hφ
local notation "expand" => ComponentBlockLayout.expandBlock layout

private def componentBlockCovectorModel (P : O → O → StripData form) (u : Fin (n+1) → ℂ)
    (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let select := (componentLimit_blockLayout hm hφ).expandBlock
  ∑ B : ConsecutiveMarkBlock (m+1), projectiveBlockCovector (blockPairData P X (select B)) d (select B) u z x

set_option maxHeartbeats 1000000 in
private theorem componentBlockCovectorModel_compact_smooth (P : O → O → StripData form)
    (F : Set ℂ) (hF : IsCompact F) (hFs : F ⊆ d.surface) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v,
      ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
        (fun p : A × ℂ × M ↦ componentBlockCovectorModel hm hφ P p.1 p.2.1 p.2.2 v)
        (closedBall u₀ ε ×ˢ (F ×ˢ univ)) := by
  apply projectiveBlockCovectorSum_compact_smooth (fun B ↦ blockPairData P X (expand B)) d expand hF hFs
  intro z hz B
  have hzNe := outputHalfPlaneCoordinate_ne_mark d (hFs hz) B.first
  obtain ⟨hRad,hLast,hNear⟩ := componentLimit_projectiveBlockMask_guards hm hφ B (W z) hzNe
  have hu := componentLimit_expandedBlock_first_mark hm hφ B
  refine ⟨fun h ↦ realBoundaryPoint_ne_one _ (hu.symm.trans h),hLast,hNear,hRad,?_⟩
  rw [projectiveBlockCenter_of_first hu]
  exact hzNe

private theorem componentBlockCovectorModel_limit (P : O → O → StripData form)
    {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    componentBlockCovectorModel hm hφ P u₀ z x = blockHamiltonianForm P Y d z x := by
  unfold componentBlockCovectorModel blockHamiltonianForm
  apply Finset.sum_congr rfl
  intro B _
  have hLabels := componentLimit_expandBlock_labels hm hφ B
  have hPair : blockPairData P X (expand B) = blockPairData P Y B := by
    unfold blockPairData
    exact congrArg (fun labels : O × O ↦ P labels.1 labels.2) hLabels
  rw [projectiveBlockCovector,componentLimit_projectiveBlockMask_eq hm hφ B (W z)
    (outputHalfPlaneCoordinate_ne_mark d hz B.first),
    projectiveBlockCenter_of_first (componentLimit_expandedBlock_first_mark hm hφ B),hPair,
    centeredReferenceCovector_finiteCoordinate]

set_option maxHeartbeats 1400000 in
private theorem componentBlockCovectorModel_eventually_pullback (P : O → O → StripData form)
    {a b : Fin (n+1)} (hab : a < b) (ha : π a.succ = (0 : Fin (m+1)).succ)
    (hb : π b.succ = (Fin.last m).succ) {F : Set ℂ} (hF : IsCompact F) (hFs : F ⊆ d.surface) :
    let g (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
    let y (k : ℕ) := ComponentCalibration.coordinate d (ds k) a b
    let u (k : ℕ) (i : Fin (n+1)) := realBoundaryPoint (y k i)
    ∀ᶠ k in atTop, ∀ z ∈ F, (g k).toFun z ∈ (ds k).surface ∧ ∀ x : M,
      (blockHamiltonianForm P X (ds k) ((g k).toFun z) x).comp
        (fderivWithin ℝ (g k).toFun closedDisc z) = componentBlockCovectorModel hm hφ P (u k) z x := by
  intro g y u
  have hG := ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb
  have hMap := eventually_mapsTo_parentSurface_of_pulledPunctures ds d g π hG hF hFs
  have hVan := calibrated_unexpandedMask_eventually_eq_zero hm hφ hab ha hb hF hFs
  filter_upwards [hMap,hVan] with k hk hkV z hz
  refine ⟨hk hz,fun x ↦ ?_⟩
  have hzS := hFs hz
  have hNe : ∀ i : Fin (n+1), W z ≠ (y k i : ℂ) :=
    calibrated_surface_coordinate_ne d (ds k) hm hab hzS (hk hz)
  rw [blockHamiltonianForm_calibrated_pullback P X hm d (ds k) a b hab hzS (hk hz) x]
  let Fm (B : ConsecutiveMarkBlock (n+1)) := blockMask (y k) B (W z) •
    centeredReferenceCovector (blockPairData P X B).hamiltonian d (y k B.first) z x
  let e : ConsecutiveMarkBlock (m+1) ↪ ConsecutiveMarkBlock (n+1) :=
    ⟨expand,(layout).expandBlock_injective⟩
  have hSum : (∑ B, Fm B) = ∑ B, Fm (expand B) := by
    symm
    calc
      (∑ B, Fm (expand B)) = ∑ B ∈ Finset.univ.map e, Fm B :=
        (Finset.sum_map Finset.univ e Fm).symm
      _ = ∑ B, Fm B := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro B _ hB
        have hNot : B ∉ range expand := by
          rintro ⟨C,rfl⟩
          exact hB (Finset.mem_map.mpr ⟨C,Finset.mem_univ _,rfl⟩)
        dsimp only [Fm]
        rw [hkV z hz B hNot,zero_smul]
  change (∑ B, Fm B) = _
  rw [hSum,componentBlockCovectorModel]
  apply Finset.sum_congr rfl
  intro B _
  rw [projectiveBlockCovector,projectiveBlockMask_real (y k) (expand B) (W z)
    (ComponentCalibration.coordinate_strictMono hm d (ds k) hab) (hNe (expand B).first),
    projectiveBlockCenter_real]

include hm hφ in
set_option maxHeartbeats 1600000 in
/-- Literal V4 Hamiltonian coefficient convergence for every labelled stable
component of the actually selected block forms, in the observed rescaling. -/
theorem componentHamiltonian_tendsto_of_block_selection (P : O → O → StripData form)
    (D : FloerGeometry (form := form) L)
    (hParent : ∀ k z, z ∈ (ds k).surface → ∀ x : M,
      (D.polygonData (n+1) X (ds k)).hamiltonianForm z x = blockHamiltonianForm P X (ds k) z x)
    (hLimit : ∀ z ∈ d.surface, ∀ x : M,
      (D.polygonData (m+1) Y d).hamiltonianForm z x = blockHamiltonianForm P Y d z x)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) (v : ℂ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (fun p : ℂ × E ↦ V4.componentHamiltonian D X (ds k) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r
        (fun p : ℂ × E ↦ V4.componentHamiltonian D Y d DiscAutomorphism.refl v p.1 ((extChartAt I x₀).symm p.2))
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  let a := firstFiniteClusterIndex hφ.1 hφ.2.1 0
  let b := firstFiniteClusterIndex hφ.1 hφ.2.1 (Fin.last m)
  have ha : π a.succ = (0 : Fin (m+1)).succ := cluster_firstFiniteClusterIndex _ _ _
  have hb : π b.succ = (Fin.last m).succ := cluster_firstFiniteClusterIndex _ _ _
  have hab : a < b := (firstFiniteClusterIndex_le hφ.1 hφ.2.1 (cluster_lastFiniteClusterIndex _ _ 0)).trans_lt
    (componentLimit_lastFiniteClusterIndex_lt_first hφ (show (0 : Fin (m+1)) < Fin.last m by change 0 < m; omega))
  let g (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
  let u (k : ℕ) (i : Fin (n+1)) := realBoundaryPoint (ComponentCalibration.coordinate d (ds k) a b i)
  have hG := ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb
  have hU := calibratedProjectiveMarks_tendsto hm hφ hab ha hb
  refine V4.componentHamiltonian_tendsto_of_parameterized_compact_agreement hm D X Y ds d g φ π hφ hG hU
    (componentBlockCovectorModel hm hφ P) (componentBlockCovectorModel_compact_smooth hm hφ P)
    (fun z hz x ↦ (componentBlockCovectorModel_limit hm hφ P hz x).trans (hLimit z hz x).symm) ?_ x₀ K hK hKS r v
  intro F hF hFs
  filter_upwards [componentBlockCovectorModel_eventually_pullback hm hφ P hab ha hb hF hFs] with k hk z hz x w
  have hp := (hk z hz).1
  have h := congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K w) ((hk z hz).2 x)
  unfold V4.componentHamiltonian
  rw [← PolygonData.hamiltonianForm_apply,hParent k ((g k).toFun z) hp x]
  exact h

end JainFirst.NativeInterface.V2
