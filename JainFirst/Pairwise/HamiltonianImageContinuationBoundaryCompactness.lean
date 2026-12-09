module

public import JainFirst.Pairwise.HamiltonianImageContinuationBoundaryAffine
public import JainFirst.StableExtraction3Exhaustion
import Mathlib.Analysis.Complex.Convex

/-!
# Closed-edge compactness for actual boundary blow-up windows

A genuine sequence of continuation strips confined to one compact chart piece
with scaled gradient bounds on each window has a single locally uniform
half-plane subsequence. The fixed boundary label is retained on the actual
limit. Neither a limiting bubble nor an interchange of continuation and
ordinary data is assumed. The value compactness here does not assert closed
edge derivative convergence.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open JainFirst.Unconditional.Extraction.SmallEnergy
  (upperHalf uniqueDiffOn_upperHalf)

local notation "R2" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, R2)
local notation "r2" => Complex.equivRealProdCLM

private theorem norm_realPair_le (z : ℂ) : ‖r2 z‖ ≤ ‖z‖ := by
  change max ‖z.re‖ ‖z.im‖ ≤ ‖z‖
  exact max_le (by simpa only [Real.norm_eq_abs] using abs_re_le_norm z)
    (by simpa only [Real.norm_eq_abs] using abs_im_le_norm z)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {input output : C(ChordInterval, M)} {L₀ L₁ : Set M}

local notation "I" => 𝓘(ℝ, E)

/-- On exhausting closed boundary windows, actual compact-image confinement
and scaled original-chart gradient bounds give local uniform value
compactness on the entire half-plane. The limit of the original manifold
values along its actual real trace is on the selected fixed brane. -/
theorem exists_continuationBoundaryChart_subseq
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (a : M) (side : Bool) (s : ℕ → ℝ) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {C : Set E} (hC : IsCompact C) (hCa : C ⊆ (extChartAt I a).target)
    (hL : IsClosed (if side then L₁ else L₀))
    (hwin : ∀ m : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ upperHalf ∩ ball 0 ((m : ℝ) + 2),
        let w := continuationBoundaryParam side (s n) (ε n) z
        stripMap (u n).map w ∈ (extChartAt I a).source ∧
        extChartAt I a (stripMap (u n).map w) ∈ C ∧
        ε n * ‖fderivWithin ℝ (extChartAt I a ∘ stripMap (u n).map) closedStrip w‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : R2 → E), StrictMono σ ∧ ContinuousOn v upperHalf ∧
      MapsTo v upperHalf C ∧
      TendstoLocallyUniformlyOn (fun n ↦
        extChartAt I a ∘ stripMap (u (σ n)).map ∘ continuationBoundaryParam side (s (σ n)) (ε (σ n)))
        v atTop upperHalf ∧
      (∀ z ∈ upperHalf,
        Tendsto (fun n ↦ stripMap (u (σ n)).map (continuationBoundaryParam side (s (σ n)) (ε (σ n)) z))
          atTop (𝓝 ((extChartAt I a).symm (v z)))) ∧
      ∀ z : R2, z.2 = 0 → (extChartAt I a).symm (v z) ∈ (if side then L₁ else L₀) := by
  let χ := extChartAt I a
  let A (n : ℕ) := continuationBoundaryParam side (s n) (ε n)
  let f (n : ℕ) := χ ∘ stripMap (u n).map ∘ A n
  let U (m : ℕ) := ball (0 : R2) ((m : ℝ) + 2)
  let K (m : ℕ) := upperHalf ∩ closedBall (0 : R2) ((m : ℝ) + 1)
  have hKsub (m : ℕ) : K m ⊆ upperHalf ∩ U m :=
    inter_subset_inter_right _ (closedBall_subset_ball (by linarith))
  have hKconv (m : ℕ) : Convex ℝ (K m) :=
    (convex_halfSpace_ge (f := fun z : R2 ↦ z.2) (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
      (convex_closedBall _ _)
  have hloc (m : ℕ) : ∃ B, ∀ᶠ n in atTop,
      MapsTo (stripMap (u n).map ∘ A n) (upperHalf ∩ U m) χ.source ∧
      MapsTo (f n) (upperHalf ∩ U m) C ∧ ContDiffOn ℝ ∞ (f n) (upperHalf ∩ U m) ∧
      ∀ z ∈ upperHalf ∩ U m, ‖fderivWithin ℝ (f n) upperHalf z‖ ≤ B := by
    obtain ⟨B, hB⟩ := hwin m
    refine ⟨B, ?_⟩
    filter_upwards [hB, eventually_mapsTo_continuationBoundaryParam side s hε hε₀ ((m : ℝ) + 2)]
      with n hn hstrip
    have hstr : MapsTo (A n) (upperHalf ∩ U m) closedStrip :=
      hstrip.mono_left (inter_subset_inter_right _ ball_subset_closedBall)
    have hchart : MapsTo (stripMap (u n).map ∘ A n) (upperHalf ∩ U m) χ.source :=
      fun z hz ↦ (hn z hz).1
    have hsmA : ContDiff ℝ ∞ (A n) := by
      change ContDiff ℝ ∞ (fun z : R2 ↦ continuationBoundaryCenter side (s n) +
        continuationBoundaryScale side (ε n) • z)
      fun_prop
    have hsm : ContMDiffOn P I ∞ (stripMap (u n).map ∘ A n) (upperHalf ∩ U m) :=
      (u n).smooth.comp hsmA.contMDiff.contMDiffOn hstr
    refine ⟨hchart, fun z hz ↦ (hn z hz).2.1, ?_, ?_⟩
    · exact ((contMDiffOn_extChartAt (x := a)).comp hsm
        (fun z hz ↦ by rw [← extChartAt_source I]; exact hchart hz)).contDiffOn
    · intro z hz
      have he := (u n).boundaryParam_chart_derivative a side (s n) (ε n)
        (isOpen_ball (x := (0 : R2)) (ε := (m : ℝ) + 2)) hstr hchart hz
      change fderivWithin ℝ (f n) upperHalf z =
        continuationBoundaryScale side (ε n) •
          fderivWithin ℝ (χ ∘ stripMap (u n).map) closedStrip (A n z) at he
      rw [he, norm_smul, Real.norm_eq_abs, abs_continuationBoundaryScale, abs_of_pos (hε n)]
      exact (hn z hz).2.2
  let HP : Set ℂ := {z | 0 ≤ z.im}
  have hHP : IsClosed HP := isClosed_le continuous_const continuous_im
  have hrK (m : ℕ) : MapsTo r2 (HP ∩ closedBall 0 (m : ℝ)) (K m) := by
    intro z hz
    refine ⟨hz.1, mem_closedBall_zero_iff.2 ((norm_realPair_le z).trans ?_)⟩
    exact (mem_closedBall_zero_iff.1 hz.2).trans (by linarith)
  have harzela : ∀ m : ℕ, ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ f (n + N) ∘ r2) (HP ∩ closedBall 0 m) ∧
      ∀ x ∈ HP ∩ closedBall 0 m, ∃ Q, IsCompact Q ∧
        ∀ n, (f (n + N) ∘ r2) x ∈ Q := by
    intro m
    obtain ⟨B, hB⟩ := hloc m
    obtain ⟨N, hN⟩ := eventually_atTop.1 hB
    have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
    have hLips (n : ℕ) (x y : R2) (hx : x ∈ K m) (hy : y ∈ K m) :
        dist (f (n + N) x) (f (n + N) y) ≤ max B 0 * dist x y := by
      have h := (hKconv m).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := f (n + N)) (f' := fderivWithin ℝ (f (n + N)) upperHalf) (C := max B 0)
        (fun z hz ↦ by
          have hd := ((hN' n).2.2.1.differentiableOn (by simp) z (hKsub m hz)).hasFDerivWithinAt
          rw [fderivWithin_inter (isOpen_ball.mem_nhds (hKsub m hz).2)] at hd
          exact hd.mono (hKsub m))
        (fun z hz ↦ ((hN' n).2.2.2 z (hKsub m hz)).trans (le_max_left _ _))
        hy hx
      simpa only [dist_eq_norm] using h
    refine ⟨N, ?_, fun x hx ↦ ⟨C, hC, fun n ↦ (hN' n).2.1 (hKsub m (hrK m hx))⟩⟩
    intro x hx
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro δ hδ
    have hc : Continuous (fun y : ℂ ↦ max B 0 * dist (r2 y) (r2 x)) :=
      continuous_const.mul ((r2).continuous.dist continuous_const)
    have ht : Tendsto (fun y : ℂ ↦ max B 0 * dist (r2 y) (r2 x))
        (𝓝[HP ∩ closedBall 0 (m : ℝ)] x) (𝓝 0) := by
      simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hδ)] with y hy hyδ n
    rw [dist_comm]
    exact (hLips n (r2 y) (r2 x) (hrK m hy) (hrK m hx)).trans_lt hyδ
  obtain ⟨σ, g, hσ, hg, hlim⟩ :=
    StableExtraction.exists_locallyUniformlyOn_subseq_of_exhausting_equicontinuity
      (f := fun n ↦ f n ∘ r2) hHP harzela
  let v : R2 → E := g ∘ (r2).symm
  have hR : MapsTo (r2).symm upperHalf HP := fun z hz ↦ by simpa [HP, upperHalf] using hz
  have hv : ContinuousOn v upperHalf := hg.comp (r2).symm.continuous.continuousOn hR
  have hlim' : TendstoLocallyUniformlyOn (fun n ↦ f (σ n)) v atTop upperHalf := by
    simpa [v, Function.comp_def] using
      hlim.comp (r2).symm hR (r2).symm.continuous.continuousOn
  have hpoint (z : R2) (hz : z ∈ upperHalf) : ∃ m : ℕ, z ∈ upperHalf ∩ U m := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    exact ⟨m, hz, mem_ball_zero_iff.2 (by linarith)⟩
  have hvC : MapsTo v upperHalf C := by
    intro z hz
    obtain ⟨m, hm⟩ := hpoint z hz
    obtain ⟨B, hB⟩ := hloc m
    exact hC.isClosed.mem_of_tendsto (hlim'.tendsto_at hz)
      ((hσ.tendsto_atTop.eventually hB).mono fun n hn ↦ hn.2.1 hm)
  have hread (z : R2) (hz : z ∈ upperHalf) :
      Tendsto (fun n ↦ stripMap (u (σ n)).map (A (σ n) z)) atTop (𝓝 (χ.symm (v z))) := by
    obtain ⟨m, hm⟩ := hpoint z hz
    obtain ⟨B, hB⟩ := hloc m
    have hx : v z ∈ χ.target := hCa (hvC hz)
    have hc : ContinuousAt (χ.symm : E → M) (v z) :=
      (continuousOn_extChartAt_symm a).continuousAt ((isOpen_extChartAt_target a).mem_nhds hx)
    refine (hc.tendsto.comp (hlim'.tendsto_at hz)).congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually hB] with n hn
    exact (χ.left_inv (hn.1 hm))
  refine ⟨σ, v, hσ, hv, hvC, hlim', hread, fun z hz ↦ ?_⟩
  exact hL.mem_of_tendsto (hread z (show 0 ≤ z.2 from hz.ge))
    (Eventually.of_forall fun n ↦ (u (σ n)).boundaryParam_fixed_trace side _ _ hz)

end JainFirst.Floer
