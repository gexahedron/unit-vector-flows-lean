module

public import JainFirst.HigherConvergenceJets

/-!
# Higher convergence on relative open chart domains

Local eventual bounds on canonical jets, together with local eventual smoothness, imply
convergence of all canonical jets on a relative open subset of a closed convex source.
Closed convex windows permit the argument to reach the source boundary.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

private theorem tendstoUniformlyOn_of_add
    {X Y : Type*} [PseudoMetricSpace Y] {f : ℕ → X → Y} {g : X → Y} {K : Set X} (N : ℕ)
    (h : TendstoUniformlyOn (fun n ↦ f (n + N)) g atTop K) :
    TendstoUniformlyOn f g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h ε hε)
  refine eventually_atTop.2 ⟨m + N, fun n hn ↦ ?_⟩
  have hN : N ≤ n := (Nat.le_add_left _ _).trans hn
  have hmn : m ≤ n - N := by omega
  simpa only [Nat.sub_add_cancel hN] using hm (n - N) hmn

/-- On a relative open part of a closed convex planar source, local eventual smoothness
and local eventual bounds on every canonical within derivative imply locally uniform
convergence of all those derivatives. The source must be the closure of its interior
locally at each of its points. -/
theorem tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D U : Set ℂ} (hD : IsClosed D) (hconv : Convex ℝ D) (huniq : UniqueDiffOn ℝ D)
    (hthick : D ⊆ closure (interior D)) (hU : IsOpen U)
    {u : ℕ → ℂ → F} {v : ℂ → F}
    (hlim : ∀ z ∈ D ∩ U, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hsm : ∀ x ∈ D ∩ U, ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (u n) (D ∩ ball x r))
    (hbd : ∀ x ∈ D ∩ U, ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ D ∩ closedBall x r, ‖iteratedFDerivWithin ℝ k (u n) D z‖ ≤ B) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (u n) D)
      (iteratedFDerivWithin ℝ k v D) atTop (D ∩ U) := by
  intro k
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  obtain ⟨rs, hrs, hsm'⟩ := hsm x hx
  obtain ⟨rb, hrb, hbd'⟩ := hbd x hx
  obtain ⟨rU, hrU, hrUU⟩ := Metric.isOpen_iff.1 hU x hx.2
  let ρ := min rb (min rs rU) / 2
  have hρ : 0 < ρ := half_pos (lt_min hrb (lt_min hrs hrU))
  have hρb : ρ ≤ rb := (half_le_self (lt_min hrb (lt_min hrs hrU)).le).trans
    (min_le_left _ _)
  have hρs : ρ < rs := (half_lt_self (lt_min hrb (lt_min hrs hrU))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρU : ρ < rU := (half_lt_self (lt_min hrb (lt_min hrs hrU))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let K := D ∩ closedBall x ρ
  let T := D ∩ ball x rs
  have hKD : K ⊆ D := inter_subset_left
  have hKT : K ⊆ T := inter_subset_inter_right _ (closedBall_subset_ball hρs)
  have hKU : K ⊆ D ∩ U := fun z hz ↦
    ⟨hz.1, hrUU (closedBall_subset_ball hρU hz.2)⟩
  have hKclosed : IsClosed K := hD.inter isClosed_closedBall
  have hKconv : Convex ℝ K := hconv.inter (convex_closedBall _ _)
  have hKuniq : UniqueDiffOn ℝ K := by
    apply uniqueDiffOn_convex hKconv
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hthick hx.1) ρ hρ
    refine ⟨y, ?_⟩
    rw [interior_inter, interior_closedBall _ hρ.ne']
    exact ⟨hy, by simpa only [mem_ball, dist_comm] using hxy⟩
  have hTuniq : UniqueDiffOn ℝ T := huniq.inter isOpen_ball
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsm'
  have hshift : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ h ↦ Nat.add_lt_add_right h N
  have hsmT (n : ℕ) : ContDiffOn ℝ ∞ (u (n + N)) T :=
    hN _ (Nat.le_add_left _ _)
  have hrest (n j : ℕ) (z : ℂ) (hz : z ∈ K) :
      iteratedFDerivWithin ℝ j (u (n + N)) K z =
        iteratedFDerivWithin ℝ j (u (n + N)) D z := by
    rw [iteratedFDerivWithin_restrict_of_contDiffOn hKuniq hTuniq hKT (hsmT n) hz j]
    exact iteratedFDerivWithin_inter (isOpen_ball.mem_nhds (hKT hz).2)
  have hbounds : ∀ j : ℕ, ∀ L, IsCompact L → L ⊆ K →
      ∃ B, ∀ᶠ n in atTop, ∀ z ∈ L,
        ‖iteratedFDerivWithin ℝ j (u (n + N)) K z‖ ≤ B := by
    intro j L _ hLK
    obtain ⟨B, hB⟩ := hbd' j
    refine ⟨B, (hshift.tendsto_atTop.eventually hB).mono fun n hn z hz ↦ ?_⟩
    rw [hrest n j z (hLK hz)]
    exact hn z ⟨(hLK hz).1, closedBall_subset_closedBall hρb (hLK hz).2⟩
  let L := D ∩ closedBall x (ρ / 2)
  have hL : IsCompact L := (isCompact_closedBall x (ρ / 2)).of_isClosed_subset
    (hD.inter isClosed_closedBall) inter_subset_right
  have hLK : L ⊆ K := inter_subset_inter_right _
    (closedBall_subset_closedBall (half_le_self hρ.le))
  have hconv' := tendstoUniformlyOn_iteratedFDerivWithin_of_eventual_compact_bounds
    hKclosed hKconv hKuniq (fun n ↦ (hsmT n).mono hKT)
    (fun z hz ↦ (hlim z (hKU hz)).comp hshift.tendsto_atTop) hbounds k L hL hLK
  have hjet (f : ℂ → F) (z : ℂ) (hz : z ∈ L) :
      iteratedFDerivWithin ℝ k f K z = iteratedFDerivWithin ℝ k f D z := by
    apply iteratedFDerivWithin_inter
    exact closedBall_mem_nhds_of_mem (closedBall_subset_ball (half_lt_self hρ) hz.2)
  have hsmall : TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (u (n + N)) D)
      (iteratedFDerivWithin ℝ k v D) atTop L :=
    (hconv'.congr (Eventually.of_forall fun n z hz ↦ hjet _ z hz)).congr_right
      (fun z hz ↦ hjet _ z hz)
  refine ⟨L, ?_, tendstoUniformlyOn_of_add N hsmall⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hρ))] with z hz hzL
  exact ⟨hz.1, hzL⟩

end JainFirst.HigherConvergence
