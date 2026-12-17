module

public import JainFirst.StripBubbleBoundaryWitness
public import JainFirst.HigherJetFixedTransport
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import all JainFirst.HigherConvergenceLocal
import all JainFirst.StripCompactnessRescaling

/-!
# Smooth transport of boundary-bubble jets through a varying time map

Local bounds of all within derivatives survive a smooth target map and pairing
with an affine time coordinate. The closed-source convergence theorem then
recovers convergence of every derivative on the original sequence.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

/-- Eventual equality on relative source windows transfers all within jets without
changing the index sequence. The equality window is chosen before the jet order. -/
theorem tendstoLocallyUniformlyOn_within_jets_congr_local
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set ℂ} (hTS : T ⊆ S) {f g : ℕ → ℂ → E} {v : ℂ → E}
    (heq : ∀ x ∈ T, ∃ r > 0, ∀ᶠ n in atTop, EqOn (f n) (g n) (S ∩ ball x r))
    (hconv : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (f n) S)
      (iteratedFDerivWithin ℝ k v S) atTop T) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (g n) S)
      (iteratedFDerivWithin ℝ k v S) atTop T := by
  intro k
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε x hx
  obtain ⟨V, hV, hnear⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (hconv k) ε hε x hx
  obtain ⟨r, hr, hfg⟩ := heq x hx
  refine ⟨V ∩ (T ∩ ball x r), inter_mem hV
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hr))), ?_⟩
  filter_upwards [hnear, hfg] with n hn hfn z hz
  have hlocal : f n =ᶠ[𝓝[S] z] g n := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2.2)] with y hy hyR
    exact hfn ⟨hy, hyR⟩
  rw [← (hlocal.iteratedFDerivWithin ℝ k).eq_of_nhdsWithin (hTS hz.2.1)]
  exact hn z hz.1

/-- Pairing two local smooth families preserves one all-order source window. -/
theorem exists_local_within_jets_prod
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {x : ℂ}
    {f : ℕ → ℂ → E} {g : ℕ → ℂ → F}
    (hfs : ∃ R > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (S ∩ ball x R))
    (hgs : ∃ R > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) (S ∩ ball x R))
    (hfb : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (f n) S z‖ ≤ B)
    (hgb : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (g n) S z‖ ≤ B) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (fun y ↦ (f n y, g n y)) S z‖ ≤ B := by
  obtain ⟨R, hR, hfs⟩ := hfs
  obtain ⟨T, hT, hgs⟩ := hgs
  obtain ⟨r, hr, hfb⟩ := hfb
  obtain ⟨s, hs, hgb⟩ := hgb
  let ρ := min (min R T) (min r s) / 2
  have hρ : 0 < ρ := half_pos (lt_min (lt_min hR hT) (lt_min hr hs))
  have hρR : ρ < R := (half_lt_self (lt_min (lt_min hR hT) (lt_min hr hs))).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hρT : ρ < T := (half_lt_self (lt_min (lt_min hR hT) (lt_min hr hs))).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hρr : ρ ≤ r := (half_le_self (lt_min (lt_min hR hT) (lt_min hr hs)).le).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρs : ρ ≤ s := (half_le_self (lt_min (lt_min hR hT) (lt_min hr hs)).le).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, hρ, fun k ↦ ?_⟩
  obtain ⟨B, hB⟩ := hfb k
  obtain ⟨C, hC⟩ := hgb k
  refine ⟨max B C, ?_⟩
  filter_upwards [hfs, hgs, hB, hC] with n hfn hgn hBn hCn z hz
  have hzR := closedBall_subset_ball hρR hz.2
  have hzT := closedBall_subset_ball hρT hz.2
  have hf : ContDiffWithinAt ℝ ∞ (f n) S z :=
    (hfn z ⟨hz.1, hzR⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzR)))
  have hg : ContDiffWithinAt ℝ ∞ (g n) S z :=
    (hgn z ⟨hz.1, hzT⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzT)))
  rw [iteratedFDerivWithin_prodMk hf hg hS hz.1 (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hBn z ⟨hz.1, closedBall_subset_closedBall hρr hz.2⟩)
    (hCn z ⟨hz.1, closedBall_subset_closedBall hρs hz.2⟩)

/-- A convergent center time and a shrinking affine time coordinate have local
uniform bounds in every within derivative on one common source window. -/
theorem exists_local_within_jets_affine_time_of_tendsto
    {S : Set ℂ} (hS : IsClosed S) (hSd : UniqueDiffOn ℝ S)
    {t ε : ℕ → ℝ} {b : ℝ} (ht : Tendsto t atTop (𝓝 b))
    (hε : Tendsto ε atTop (𝓝 0)) (x : ℂ) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (fun y : ℂ ↦ t n + ε n * y.im) S z‖ ≤ B := by
  let A (q : (ℝ × ℝ) × ℂ) : ℝ := q.1.1 + q.1.2 * q.2.im
  have hA : ContDiff ℝ ∞ A :=
    contDiff_fst.fst.add (contDiff_fst.snd.mul
      (Complex.imCLM.contDiff.comp contDiff_snd))
  let K := S ∩ closedBall x 1
  have hK : IsCompact K := (isCompact_closedBall x 1).of_isClosed_subset
    (hS.inter isClosed_closedBall) inter_subset_right
  have hC : IsCompact (closedBall ((b, 0) : ℝ × ℝ) 1 ×ˢ K) :=
    (isCompact_closedBall _ _).prod hK
  have hparam : Tendsto (fun n ↦ (t n, ε n)) atTop (𝓝 (b, 0)) :=
    ht.prodMk_nhds hε
  have hparamBound : ∀ᶠ n in atTop, (t n, ε n) ∈ closedBall ((b, 0) : ℝ × ℝ) 1 :=
    (hparam.eventually (ball_mem_nhds _ zero_lt_one)).mono fun _ hn ↦ ball_subset_closedBall hn
  refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
  have hj : ContinuousOn (fun q : (ℝ × ℝ) × ℂ ↦
      iteratedFDerivWithin ℝ k (fun y ↦ A (q.1, y)) S q.2) (univ ×ˢ S) :=
    hA.contDiffOn.continuousOn_iteratedFDerivWithin_prod_right
      (uniqueDiffOn_univ.prod hSd) k (by simp)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    (hj.mono fun _ h ↦ ⟨mem_univ _, h.2.1⟩)
  refine ⟨B, hparamBound.mono fun n hn z hz ↦ ?_⟩
  exact hB ((t n, ε n), z) ⟨hn, hz⟩

/-- An affine shrinking time coordinate has local uniform bounds in every within
derivative, with one source radius before the derivative order. -/
theorem exists_local_within_jets_affine_time
    {S : Set ℂ} (hS : IsClosed S) (hSd : UniqueDiffOn ℝ S)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (b : ℝ) (x : ℂ) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (fun y : ℂ ↦ b + ε n * y.im) S z‖ ≤ B := by
  let A (q : ℝ × ℂ) : ℝ := b + q.1 * q.2.im
  have hA : ContDiff ℝ ∞ A :=
    contDiff_const.add (contDiff_fst.mul (Complex.imCLM.contDiff.comp contDiff_snd))
  let K := S ∩ closedBall x 1
  have hK : IsCompact K := (isCompact_closedBall x 1).of_isClosed_subset
    (hS.inter isClosed_closedBall) inter_subset_right
  have hC : IsCompact (closedBall (0 : ℝ) 1 ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have hεb : ∀ᶠ n in atTop, ε n ∈ closedBall (0 : ℝ) 1 :=
    (hε.eventually (ball_mem_nhds _ zero_lt_one)).mono fun _ hn ↦ ball_subset_closedBall hn
  refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
  have hj : ContinuousOn (fun q : ℝ × ℂ ↦
      iteratedFDerivWithin ℝ k (fun y ↦ A (q.1, y)) S q.2) (univ ×ˢ S) :=
    hA.contDiffOn.continuousOn_iteratedFDerivWithin_prod_right
      (uniqueDiffOn_univ.prod hSd) k (by simp)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hj.mono fun _ h ↦ ⟨mem_univ _, h.2.1⟩)
  refine ⟨B, hεb.mono fun n hn z hz ↦ ?_⟩
  exact hB (ε n, z) ⟨hn, hz⟩

/-- A fixed smooth target map preserves all closed-source jets on the same
sequence. Only convergence of input values and local input jet bounds are used. -/
theorem tendstoLocallyUniformlyOn_within_jets_comp_target
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D Ω : Set ℂ} (hD : IsClosed D) (hc : Convex ℝ D) (hd : UniqueDiffOn ℝ D)
    (ht : D ⊆ closure (interior D)) (hΩ : IsOpen Ω)
    {f : ℕ → ℂ → E} {v : ℂ → E} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hvU : MapsTo v (D ∩ Ω) U)
    (hlim : ∀ x ∈ D ∩ Ω, Tendsto (fun p : ℕ × ℂ ↦ f p.1 p.2)
      (atTop ×ˢ 𝓝[D] x) (𝓝 (v x)))
    (hsm : ∀ x ∈ D ∩ Ω, ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (f n) (D ∩ ball x r))
    (hbd : ∀ x ∈ D ∩ Ω, ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ D ∩ closedBall x r, ‖iteratedFDerivWithin ℝ k (f n) D z‖ ≤ B) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (g ∘ f n) D)
      (iteratedFDerivWithin ℝ k (g ∘ v) D) atTop (D ∩ Ω) := by
  have hpoint (x : ℂ) (hx : x ∈ D ∩ Ω) :
      Tendsto (fun n ↦ g (f n x)) atTop (𝓝 (g (v x))) :=
    (hg.continuousOn.continuousAt (hU.mem_nhds (hvU hx))).tendsto.comp
      ((hlim x hx).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hx.1)))
  have hgs (x : ℂ) (hx : x ∈ D ∩ Ω) : ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (g ∘ f n) (D ∩ ball x r) := by
    obtain ⟨R, hR, hs⟩ := hsm x hx
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      ((hlim x hx).eventually (hU.mem_nhds (hvU hx)))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
    refine ⟨min R r, lt_min hR hr, ?_⟩
    filter_upwards [hP, hs] with n hn hsn
    exact hg.comp (hsn.mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))))
      (fun z hz ↦ hnear hn (hrV ⟨ball_subset_ball (min_le_right _ _) hz.2, hz.1⟩))
  exact HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    hD hc hd ht hΩ hpoint hgs (fun x hx ↦
      HigherConvergence.exists_local_jets_comp_target hd hU (hvU hx) hg
        (hsm x hx) (hlim x hx) (hbd x hx))

end JainFirst.StripCompactness
