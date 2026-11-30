module

public import JainFirst.Floer.ConsecutiveBlockSeedCompactModels
public import JainFirst.Floer.ConsecutiveBlockSeedGeometry
public import JainFirst.Floer.ConsecutiveBlockSeedLayout
public import JainFirst.Floer.ConsecutiveBlockHamiltonianLimits
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.Floer.ConsecutiveBlockHamiltonianLimits
import all JainFirst.Floer.ConsecutiveBlockSeedCompactModels
import all JainFirst.Floer.ConsecutiveBlockSeedCovectorModels

/-! Literal component-wise all-order convergence of the interior Hamiltonian family. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → PolygonDomain (n+1)} {d : PolygonDomain (m+1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "A" => Fin (n+1) → ℂ
local notation "W" => outputHalfPlaneCoordinate d
local notation "Layout" => componentLimit_projectiveBlockCoreLayout hm hφ
local notation "u₀" => componentProjectiveMarks d π

include hφ in
set_option maxHeartbeats 1900000 in
/-- Exact positive readback on compact subsets in the calibrated frame. -/
theorem seedCovectorModel_eventually_pullback {M : Type} (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    {a b : Fin (n+1)} (hab : a < b) (ha : π a.succ = (0 : Fin (m+1)).succ)
    (hb : π b.succ = (Fin.last m).succ) {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    let g (j : ℕ) := ComponentCalibration.gauge hm d (ds j) a b hab
    let c (j : ℕ) := ComponentCalibration.coordinate d (ds j) a b
    let u (j : ℕ) (i : Fin (n+1)) := realBoundaryPoint (c j i)
    ∀ᶠ j in atTop, ∀ z ∈ K, (g j).toFun z ∈ (ds j).surface ∧ ∀ x,
      (blockSeedHamiltonian seed η (ds j) ((g j).toFun z) x).comp (fderivWithin ℝ (g j).toFun closedDisc z) =
        (Layout).seedCovectorModel seed η (u j) z x := by
  intro g c u
  have hG := ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb
  have hMap := eventually_mapsTo_parentSurface_of_pulledPunctures ds d g π hG hK hKS
  have hu : Tendsto u atTop (𝓝 (Layout).marks) := by
    rw [componentLimit_projectiveBlockCoreLayout_marks]
    exact calibratedProjectiveMarks_tendsto hm hφ hab ha hb
  obtain ⟨ε,hε,hOmit⟩ := (Layout).exists_compact_discard K hK hKS
  have hU := hu.eventually (Metric.closedBall_mem_nhds _ hε)
  filter_upwards [hMap,hU] with j hj hjU z hz
  refine ⟨hj hz,fun x ↦ ?_⟩
  let S := ComponentCalibration.affine hm d (ds j) a b hab
  have hAt : ContDiffAt ℝ ∞ W z :=
    contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ d) (z := id) contDiffAt_const contDiffAt_id (hKS hz)
  let F (q : A × ℂ) := W q.2
  have hF : ContDiffAt ℝ ∞ F (u j,z) :=
    ContDiffAt.comp (u j,z) (g := W) (f := Prod.snd) hAt contDiffAt_snd
  have hWithin : ∀ᶠ t in 𝓝[d.surface] z, t ∈ d.surface := self_mem_nhdsWithin
  have hEq : (outputHalfPlaneCoordinate (ds j) ∘ (g j).toFun) =ᶠ[𝓝[d.surface] z]
      fun t ↦ (S.scale : ℂ) * F (u j,t) + (S.offset : ℂ) :=
    hWithin.mono (fun _ ht ↦ ComponentCalibration.gauge_outputHalfPlaneCoordinate hm d (ds j) a b hab ht)
  have hMark (i : Fin (n+1)) : finiteCoordinate (ds j) i = S.scale * c j i + S.offset := by
    simpa only [BoundaryAffine.apply,S,c] using (ComponentCalibration.affine_coordinate hm d (ds j) a b hab i).symm
  have hOrd : StrictMono (c j) := ComponentCalibration.coordinate_strictMono hm d (ds j) hab
  obtain ⟨hAngular,hBody⟩ := hOmit z hz (u j) hjU (c j) hOrd (fun _ ↦ rfl)
  have hNe : ∀ i, W z ≠ (c j i : ℂ) := calibrated_surface_coordinate_ne d (ds j) hm hab (hKS hz) (hj hz)
  exact projectiveBlockSeedCovector_eq_pullback seed η (Layout).block d (ds j) (g j) (hKS hz) (hj hz)
    (u := id) hF (c j) hOrd (fun _ ↦ rfl) S.scale_pos hEq hMark (hAngular hNe) hBody x

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 w))

local notation "D₀" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFloerGeometry seed η hη (D₀)

include hm hφ in
set_option maxHeartbeats 2600000 in
/-- The full selected Hamiltonian, including the interior variation, has the same literal V4 jets. -/
theorem componentHamiltonian_tendsto_of_blockSeed (hn : 1 ≤ n)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) (v : ℂ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (fun p : ℂ × E ↦ V4.componentHamiltonian (D) X (ds k) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r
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
  let Q (w : A) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
    componentBlockCovectorModel hm hφ P w z x + (Layout).seedCovectorModel seed η w z x
  have hG := ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb
  have hU := calibratedProjectiveMarks_tendsto hm hφ hab ha hb
  have hn' : 2 ≤ n+1 := by omega
  have hm' : 2 ≤ m+1 := by omega
  refine V4.componentHamiltonian_tendsto_of_parameterized_compact_agreement hm (D) X Y ds d g φ π hφ hG hU
    Q ?_ ?_ ?_ x₀ K hK hKS r v
  · intro F hF hFs
    obtain ⟨ε₁,hε₁,hSmooth₁⟩ := componentBlockCovectorModel_compact_smooth hm hφ P F hF hFs
    obtain ⟨ε₂,hε₂,hSmooth₂⟩ := (Layout).seedCovectorModel_compact_smooth seed (componentLimit_projectiveSeedRegular hm hφ) η hη F hF hFs
    rw [componentLimit_projectiveBlockCoreLayout_marks] at hSmooth₂
    refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,fun w ↦ ?_⟩
    exact ((hSmooth₁ w).mono (prod_mono (Metric.closedBall_subset_closedBall (min_le_left _ _)) (Subset.rfl))).add
      ((hSmooth₂ w).mono (prod_mono (Metric.closedBall_subset_closedBall (min_le_right _ _)) (Subset.rfl)))
  · intro z hz x
    dsimp only [Q]
    rw [componentBlockCovectorModel_limit hm hφ P hz x,← componentLimit_projectiveBlockCoreLayout_marks hm hφ,
      (Layout).seedCovectorModel_limit seed (componentLimit_projectiveSeedSelector_layout hm hφ seed) η hz x,blockSeedFloerGeometry_stable_form seed η hη (D₀) hm',
      blockFloerGeometry_form d hm' P Y J hJ degree hz x]
  · intro F hF hFs
    filter_upwards [componentBlockCovectorModel_eventually_pullback hm hφ P hab ha hb hF hFs,
      seedCovectorModel_eventually_pullback hm hφ seed η hab ha hb hF hFs] with k hk hkCore z hz x w
    have hp := (hk z hz).1
    have h₁ := congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K w) ((hk z hz).2 x)
    have h₂ := congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K w) ((hkCore z hz).2 x)
    unfold V4.componentHamiltonian
    rw [← PolygonData.hamiltonianForm_apply,blockSeedFloerGeometry_stable_form seed η hη (D₀) hn',
      blockFloerGeometry_form (ds k) hn' P X J hJ degree hp x]
    exact congrArg₂ (·+·) h₁ h₂

end JainFirst.NativeInterface.V2
