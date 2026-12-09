module

public import JainFirst.StableExtraction3Source
public import JainFirst.StableExtraction3Exhaustion
public import JainFirst.Floer.Cards.MinimalDiscCompactnessInterior
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Smooth C¹ limits on exhausting plane domains

Only a tail of the sequence must be a bounded-gradient solution on each plane
window. The window-dependent tails suffice for value extraction. The interior
derivative estimate and uniqueness of the value limit then give C¹ convergence.
No equation or regularity outside those windows is imposed on the original maps.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

private theorem closedBall_uniqueDiff {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall (0 : ℂ) r) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ hr.ne']
    exact nonempty_ball.2 hr)

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [CompactSpace M] [FiniteDimensional ℝ W] in
private theorem closedBall_derivative_equicontinuity
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} {u : ℕ → ℂ → M} {w : ℂ → W}
    {r : ℝ} (hr : 0 < r)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u n) (ball 0 (r + 1)))
    (hcr : ∀ n z, z ∈ ball 0 (r + 1) → mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z I =
      J n (u n z) (mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z (1 : ℂ)))
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 1 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    (hw : Continuous w) (hwM : MapsTo w univ (range e))
    (hlim : TendstoLocallyUniformly (fun n ↦ e ∘ u n) w atTop)
    {C : ℝ} (hbd : ∀ n z, z ∈ ball 0 (r + 1) → ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    EquicontinuousOn (fun n ↦ fderivWithin ℝ (e ∘ u n) (closedBall 0 r))
      (closedBall 0 r) := by
  let S := closedBall (0 : ℂ) r
  let U := ball (0 : ℂ) (r + 1)
  have hSU : S ⊆ U := closedBall_subset_ball (by linarith)
  have huniq := closedBall_uniqueDiff hr
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℝ (e ∘ u n) z :=
    (contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.of_le (by norm_num)).comp_contMDiffOn (hu n))).contDiffAt
        (isOpen_ball.mem_nhds hz) |>.differentiableAt (by norm_num)
  have heq (n : ℕ) (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ (e ∘ u n) S z = fderivWithin ℝ (e ∘ u n) U z := by
    rw [fderivWithin_eq_fderiv (huniq z hz) (hd n z (hSU hz)),
      fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hSU hz))]
  intro x hx
  have hi := JainFirst.equicontinuousWithinAt_embedded_fderivWithin_of_interior_source
    he he' isOpen_ball.uniqueDiffOn (x := x) hu
    (fun n z hz ↦ by
      simpa only [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] using hcr n z hz)
    hconv (Z := ∅) (by simpa using hw.continuousOn)
    (by simpa using hwM.mono_left (subset_univ U))
    (by simpa using (tendstoLocallyUniformlyOn_univ.2 hlim).mono (subset_univ U))
    (fun K _ hKU ↦ ⟨C, fun n z hz ↦ by
      rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hKU hz).1)]
      exact hbd n z (hKU hz).1⟩)
    (by simpa only [isOpen_ball.interior_eq, Finset.coe_empty, sdiff_empty] using hSU hx)
  simp only [Finset.coe_empty, sdiff_empty] at hi
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hi ⊢
  intro δ hδ
  have ht : Tendsto id (𝓝[S] x) (𝓝[U] x) :=
    continuousWithinAt_id.tendsto_nhdsWithin hSU
  filter_upwards [self_mem_nhdsWithin, ht.eventually (hi δ hδ)] with z hz hnear n
  rw [heq n x hx, heq n z hz]
  simpa only [id_eq] using hnear n

/-- Solutions on exhausting plane windows with eventual local first-derivative
bounds give a smooth limiting solution and embedded local C¹ convergence.
Each window may have its own initial index; maps outside the windows are unrestricted. -/
theorem exists_smooth_plane_limit_of_exhausting_derivative_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 1 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    {u : ℕ → ℂ → M}
    (hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u n) (ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ ball 0 ((m : ℝ) + 2),
        mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z I =
          J n (u n z) (mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff 𝓘(ℝ, ℂ) Iₘ ∞ v ∧
      (∀ z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z I = J₀ (v z) (mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ))) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (e ∘ u (σ n))) (fderiv ℝ (e ∘ v)) atTop := by
  let S (m : ℕ) := closedBall (0 : ℂ) ((m : ℝ) + 1)
  let U (m : ℕ) := ball (0 : ℂ) ((m : ℝ) + 2)
  have hSU (m : ℕ) : S m ⊆ U m := closedBall_subset_ball (by linarith)
  have huniq (m : ℕ) : UniqueDiffOn ℝ (S m) := closedBall_uniqueDiff (by positivity)
  have hcompact : ∀ m : ℕ, ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ e ∘ u (n + N)) (univ ∩ closedBall 0 m) ∧
      ∀ x ∈ univ ∩ closedBall 0 m, ∃ Q, IsCompact Q ∧
        ∀ n, (e ∘ u (n + N)) x ∈ Q := by
    intro m
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC
    have hn (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
    have hf (n : ℕ) : ContDiffOn ℝ 3 (e ∘ u (n + N)) (U m) :=
      contMDiffOn_iff_contDiffOn.1
        ((he'.contMDiff.of_le (by norm_num)).comp_contMDiffOn (hn n).1)
    have hd (n : ℕ) (z : ℂ) (hz : z ∈ S m) :=
      ((hf n).contDiffAt (isOpen_ball.mem_nhds (hSU m hz))).differentiableAt (by norm_num)
    have hb (n : ℕ) (z : ℂ) (hz : z ∈ S m) :
        ‖fderivWithin ℝ (e ∘ u (n + N)) (S m) z‖ ≤ C := by
      rw [fderivWithin_eq_fderiv (huniq m z hz) (hd n z hz)]
      exact ((hn n).2 z (hSU m hz)).2
    have hequi := HigherConvergence.equicontinuousOn_of_compact_within_derivative_bounds
      isClosed_closedBall (convex_closedBall _ _)
      (fun n z hz ↦ (hd n z hz).differentiableWithinAt)
      (fun K _ hKS ↦ ⟨C, fun n z hz ↦ hb n z (hKS hz)⟩)
    refine ⟨N, hequi.mono (fun z hz ↦ ?_), fun x _ ↦
      ⟨range e, isCompact_range he.continuous, fun n ↦ mem_range_self _⟩⟩
    exact mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.2).trans (by linarith))
  obtain ⟨φ, w, hφ, hw, hlim⟩ :=
    exists_locallyUniformlyOn_subseq_of_exhausting_equicontinuity
      (f := fun n ↦ e ∘ u n) isClosed_univ hcompact
  have hw' : Continuous w := continuousOn_univ.1 hw
  have hlim' := tendstoLocallyUniformlyOn_univ.1 hlim
  have hwM : MapsTo w univ (range e) := fun z hz ↦
    (isCompact_range he.continuous).isClosed.mem_of_tendsto (hlim.tendsto_at hz)
      (Eventually.of_forall fun n ↦ mem_range_self (u (φ n) z))
  have : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w
  have hev : e ∘ v = w := funext fun z ↦ invFun_eq (hwM (mem_univ z))
  have hlimv : TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop := by
    rwa [hev]
  have hdata (m : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ n,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u (φ (n + N))) (U m) ∧
      ∀ z ∈ U m, mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z I =
        J (φ (n + N)) (u (φ (n + N)) z)
          (mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u (φ (n + N))) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hC)
    exact ⟨N, C, fun n ↦ hN (n + N) (Nat.le_add_left _ _)⟩
  choose N C hN using hdata
  have hs (m : ℕ) : StrictMono (fun n : ℕ ↦ n + N m) :=
    fun _ _ h ↦ Nat.add_lt_add_right h _
  let a (m n : ℕ) := φ (n + N m)
  have ha (m : ℕ) : StrictMono (a m) := hφ.comp (fun _ _ h ↦ Nat.add_lt_add_right h _)
  have hf (m n : ℕ) : ContDiffOn ℝ 3 (e ∘ u (a m n)) (U m) :=
    contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.of_le (by norm_num)).comp_contMDiffOn (hN m n).1)
  have hdiff (m n : ℕ) (z : ℂ) (hz : z ∈ S m) :
      DifferentiableAt ℝ (e ∘ u (a m n)) z :=
    ((hf m n).contDiffAt (isOpen_ball.mem_nhds (hSU m hz))).differentiableAt (by norm_num)
  have hb (m n : ℕ) (z : ℂ) (hz : z ∈ S m) :
      ‖fderivWithin ℝ (e ∘ u (a m n)) (S m) z‖ ≤ C m := by
    rw [fderivWithin_eq_fderiv (huniq m z hz) (hdiff m n z hz)]
    exact ((hN m n).2 z (hSU m hz)).2
  have hc (m : ℕ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (k : ℕ) (hk : k ≤ 1)
      (p : M) (y : E) (hy : y ∈ (extChartAt Iₘ p).target) :
      TendstoContDiffAt ℝ k (fun n ↦ (J (a m (ψ n))).inChart p)
        (J₀.inChart p) atTop y := by
    refine tendstoContDiffAt_iff.2 fun j hj ↦ ?_
    exact ((hconv p y hy).tendsto_iteratedFDeriv (hj.trans hk)).comp
      (((ha m).comp hψ).tendsto_atTop.prodMap tendsto_id)
  have hequi (m : ℕ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      EquicontinuousOn (fun n ↦ fderivWithin ℝ (e ∘ u (a m (ψ n))) (S m)) (S m) := by
    have hU : ball (0 : ℂ) ((m : ℝ) + 1 + 1) = U m := by
      change ball (0 : ℂ) ((m : ℝ) + 1 + 1) = ball 0 ((m : ℝ) + 2)
      congr 1
      ring
    apply closedBall_derivative_equicontinuity he he' (by positivity)
      (fun n ↦ by simpa only [hU] using (hN m (ψ n)).1)
      (fun n z hz ↦ ((hN m (ψ n)).2 z (hU ▸ hz)).1)
      (fun p y hy ↦ hc m ψ hψ 1 le_rfl p y hy) hw' hwM
    · simpa only [a, Function.comp_def] using hlim'.comp_tendsto
        ((hs m).comp hψ).tendsto_atTop
    · exact fun n z hz ↦ ((hN m (ψ n)).2 z (hU ▸ hz)).2
  have hreg (m : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 1 v (S m) ∧
      ∀ z ∈ S m, mfderivWithin 𝓘(ℝ, ℂ) Iₘ v (S m) z I =
        J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ v (S m) z (1 : ℂ)) := by
    have hmd (n : ℕ) (z : ℂ) (hz : z ∈ S m) :
        MDifferentiableAt 𝓘(ℝ, ℂ) Iₘ (u (a m n)) z :=
      ((hN m n).1.contMDiffAt (isOpen_ball.mem_nhds (hSU m hz))).mdifferentiableAt
        (by norm_num)
    obtain ⟨ψ, vm, hψ, hvm, hvmval, _, hvmcr⟩ :=
      exists_C1_subseq_of_closedSource_derivative_equicontinuity he he'
        isClosed_closedBall (convex_closedBall _ _) (huniq m)
        (fun p y hy ↦ hc m id strictMono_id 0 (by omega) p y hy)
        (fun n ↦ (hN m n).1.mono (hSU m))
        (fun n z hz ↦ by
          rw [mfderivWithin_eq_mfderiv (huniq m z hz).uniqueMDiffWithinAt (hmd n z hz)]
          exact ((hN m n).2 z (hSU m hz)).1)
        (fun K _ hKS ↦ ⟨C m, fun n z hz ↦ hb m n z (hKS hz)⟩)
        (fun {ψ _} hψ _ _ _ ↦ hequi m ψ hψ)
    have heq : EqOn v vm (S m) := by
      intro z hz
      apply he.injective
      exact tendsto_nhds_unique
        (((tendstoLocallyUniformlyOn_univ.2 hlimv).tendsto_at (mem_univ z)).comp
          ((hs m).comp hψ).tendsto_atTop)
        (hvmval.tendsto_at hz)
    refine ⟨hvm.congr heq, fun z hz ↦ ?_⟩
    rw [mfderivWithin_congr_of_mem heq hz, heq hz]
    exact hvmcr z hz
  have hglobal : ContMDiff 𝓘(ℝ, ℂ) Iₘ 1 v ∧
      ∀ z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z I =
        J₀ (v z) (mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ)) := by
    have hnear (z : ℂ) : ∃ m : ℕ, S m ∈ 𝓝 z ∧ z ∈ S m := by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
      have hz : z ∈ ball (0 : ℂ) ((m : ℝ) + 1) :=
        mem_ball_zero_iff.2 (by linarith)
      exact ⟨m, closedBall_mem_nhds_of_mem hz, ball_subset_closedBall hz⟩
    constructor
    · intro z
      obtain ⟨m, hm, hz⟩ := hnear z
      exact (hreg m).1.contMDiffAt hm
    · intro z
      obtain ⟨m, hm, hz⟩ := hnear z
      simpa only [mfderivWithin_of_mem_nhds hm] using (hreg m).2 z hz
  have hvsm : ContMDiff 𝓘(ℝ, ℂ) Iₘ ∞ v := contMDiffOn_univ.1
    (Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation J₀ isOpen_univ
      hglobal.1.contMDiffOn (fun z _ ↦ hglobal.2 z))
  refine ⟨φ, v, hφ, hvsm, hglobal.2, hlimv, ?_⟩
  apply tendstoLocallyUniformlyOn_univ.1
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z _
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  have hz : z ∈ ball (0 : ℂ) ((m : ℝ) + 1) := mem_ball_zero_iff.2 (by linarith)
  have hjet := HigherConvergence.tendstoUniformlyOn_fderivWithin_of_equicontinuity
    isClosed_closedBall (convex_closedBall _ _) (huniq m)
    (fun n x hx ↦ (hdiff m n x hx).differentiableWithinAt)
    (fun x _ ↦ ((tendstoLocallyUniformlyOn_univ.2 hlimv).tendsto_at (mem_univ x)).comp
      (hs m).tendsto_atTop)
    (hequi m id strictMono_id) (fun x hx ↦ ⟨C m, fun n ↦ hb m n x hx⟩)
    (isCompact_closedBall _ _) Subset.rfl
  have hdv : Differentiable ℝ (e ∘ v) := (contMDiff_iff_contDiff.1
    ((he'.contMDiff.of_le (by simp)).comp hglobal.1)).differentiable_one
  have hjet' : TendstoUniformlyOn (fun n ↦ fderiv ℝ (e ∘ u (a m n)))
      (fderiv ℝ (e ∘ v)) atTop (S m) :=
    (hjet.congr (Eventually.of_forall fun n x hx ↦
      fderivWithin_eq_fderiv (huniq m x hx) (hdiff m n x hx))).congr_right
        (fun x hx ↦ fderivWithin_eq_fderiv (huniq m x hx) (hdv x))
  refine ⟨S m, by simpa only [nhdsWithin_univ] using closedBall_mem_nhds_of_mem hz, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hjet' ⊢
  intro δ hδ
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hjet' δ hδ)
  filter_upwards [eventually_ge_atTop (K + N m)] with n hn x hx
  simpa only [a, Nat.sub_add_cancel (show N m ≤ n by omega)] using
    hK (n - N m) (by omega) x hx

end JainFirst.StableExtraction
