module

public import JainFirst.HigherJetCanonicalTransport
import Mathlib.Order.Filter.Finite

/-!
# Local jet bounds under fixed smooth coordinate changes

Finite-order chain estimates preserve eventual bounds, with thresholds allowed to
depend on the order. Local smooth changes of target coordinates preserve a single
all-order source window.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

/-- Within-jet composition with eventual finite-order bounds. A finite intersection
of eventual bounds suffices at each order; no common threshold for all orders is needed. -/
theorem exists_eventual_within_jet_bounds_comp
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {S K : Set A} {T : Set B} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hKS : K ⊆ S) {f : ℕ → A → B} {g : ℕ → B → C}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) S)
    (hg : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) T)
    (hm : ∀ᶠ n in atTop, MapsTo (f n) S T)
    (hinner : ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ k (f n) S x‖ ≤ B)
    (houter : ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ i ≤ k, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ i (g n) T (f n x)‖ ≤ B) :
    ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ k (g n ∘ f n) S x‖ ≤ B := by
  classical
  choose b hb using hinner
  intro k
  let D := 1 + ∑ i : Fin (k + 1), max (b i) 0
  have hD : 1 ≤ D := by
    have h : 0 ≤ ∑ i : Fin (k + 1), max (b i) 0 :=
      Finset.sum_nonneg (fun (i : Fin (k + 1)) _ => le_max_right (b i) 0)
    dsimp [D]
    linarith
  have hbD (i : Fin (k + 1)) : b i ≤ D := by
    have h : max (b i) 0 ≤ ∑ j : Fin (k + 1), max (b j) 0 :=
      Finset.single_le_sum (fun (j : Fin (k + 1)) _ => le_max_right (b j) 0)
        (Finset.mem_univ i)
    exact (le_max_left _ _).trans (h.trans (by dsimp [D]; linarith))
  have he : ∀ᶠ n in atTop, ∀ i : Fin (k + 1), ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ (i : ℕ) (f n) S x‖ ≤ b i :=
    eventually_all.2 fun i => hb i
  obtain ⟨C, hC⟩ := houter k
  refine ⟨k.factorial * C * D ^ k, ?_⟩
  filter_upwards [hf, hg, hm, he, hC] with n hfn hgn hmn hn hCn x hx
  apply norm_iteratedFDerivWithin_comp_le hgn hfn (by simp) hT hS hmn (hKS hx)
    (fun i hi => hCn i hi x hx)
  intro i hi hik
  exact (hn ⟨i, by omega⟩ x hx).trans ((hbD ⟨i, by omega⟩).trans
    (le_self_pow₀ hD (by omega)))

/-- A fixed smooth target-coordinate change preserves local all-order within-jet
bounds. Joint convergence of values supplies one compact image window before the order. -/
theorem exists_local_jets_comp_target
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℂ} (hS : UniqueDiffOn ℝ S)
    {x : ℂ} {y : E} {f : ℕ → ℂ → E} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hy : y ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hsm : ∃ R > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (S ∩ ball x R))
    (hlim : Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝[S] x) (𝓝 y))
    (hjets : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (f n) S z‖ ≤ B) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (g ∘ f n) S z‖ ≤ B := by
  obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.1 hU y hy
  let c := t / 2
  have hc : 0 < c := half_pos ht
  have hcU : closedBall y c ⊆ U := (closedBall_subset_ball (half_lt_self ht)).trans htU
  obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
    (hlim.eventually (ball_mem_nhds y hc))
  obtain ⟨rv, hrv, hrvV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  obtain ⟨R, hR, hsm⟩ := hsm
  obtain ⟨r, hr, hjets⟩ := hjets
  let ρ := min r (min R rv) / 2
  have hρ : 0 < ρ := half_pos (lt_min hr (lt_min hR hrv))
  have hρr : ρ ≤ r := (half_le_self (lt_min hr (lt_min hR hrv)).le).trans (min_le_left _ _)
  have hρR : ρ ≤ R := (half_le_self (lt_min hr (lt_min hR hrv)).le).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρv : ρ ≤ rv := (half_le_self (lt_min hr (lt_min hR hrv)).le).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let D := S ∩ ball x ρ
  let K := S ∩ closedBall x (ρ / 2)
  have hKD : K ⊆ D := fun z hz => ⟨hz.1, closedBall_subset_ball (half_lt_self hρ) hz.2⟩
  have hm : ∀ᶠ n in atTop, MapsTo (f n) D (closedBall y c) :=
    hP.mono fun n hn z hz => ball_subset_closedBall
      (hnear hn (hrvV ⟨ball_subset_ball hρv hz.2, hz.1⟩))
  have hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) D :=
    hsm.mono fun n hn => hn.mono (inter_subset_inter_right _ (ball_subset_ball hρR))
  have hb := exists_eventual_within_jet_bounds_comp (hS.inter isOpen_ball) hU.uniqueDiffOn
    hKD hf (Eventually.of_forall fun _ => hg) (hm.mono fun n hn => hn.mono_right hcU)
    (fun k => ?_) (fun k => ?_)
  · refine ⟨ρ / 2, half_pos hρ, fun k => ?_⟩
    obtain ⟨B, hB⟩ := hb k
    exact ⟨B, hB.mono fun n hn z hz => by
      have h := hn z hz
      change ‖iteratedFDerivWithin ℝ k (g ∘ f n) (S ∩ ball x ρ) z‖ ≤ B at h
      rwa [iteratedFDerivWithin_inter_open isOpen_ball (hKD hz).2] at h⟩
  · obtain ⟨B, hB⟩ := hjets k
    refine ⟨B, hB.mono fun n hn z hz => ?_⟩
    change ‖iteratedFDerivWithin ℝ k (f n) (S ∩ ball x ρ) z‖ ≤ B
    rw [iteratedFDerivWithin_inter_open isOpen_ball (hKD hz).2]
    exact hn z ⟨hz.1, closedBall_subset_closedBall
      ((half_le_self hρ.le).trans hρr) hz.2⟩
  · obtain ⟨B, -, hB⟩ := (hg.of_le (m := k) (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      hU (isCompact_closedBall y c) hcU
    refine ⟨B, hm.mono fun n hn i hi z hz => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen i hU (hcU (hn (hKD hz)))]
    exact hB i hi _ (hn (hKD hz))

/-- Equality on a common relative neighbourhood transports local bounds for all within
jets. Neither the equality neighbourhood nor the resulting radius depends on the order. -/
theorem exists_local_jets_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℂ} {x : ℂ} {f g : ℕ → ℂ → E} {R : ℝ} (hR : 0 < R)
    (heq : ∀ᶠ n in atTop, EqOn (f n) (g n) (S ∩ ball x R))
    (hjets : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (f n) S z‖ ≤ B) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (g n) S z‖ ≤ B := by
  obtain ⟨r, hr, hjets⟩ := hjets
  let ρ := min r R / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hR)
  have hρr : ρ ≤ r := (half_le_self (lt_min hr hR).le).trans (min_le_left _ _)
  have hρR : ρ < R := (half_lt_self (lt_min hr hR)).trans_le (min_le_right _ _)
  refine ⟨ρ, hρ, fun k => ?_⟩
  obtain ⟨B, hB⟩ := hjets k
  refine ⟨B, ?_⟩
  filter_upwards [heq, hB] with n hn hBn z hz
  have hfg : f n =ᶠ[𝓝[S] z] g n := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (closedBall_subset_ball hρR hz.2))] with y hy hyR
    exact hn ⟨hy, hyR⟩
  rw [← (hfg.iteratedFDerivWithin ℝ k).eq_of_nhdsWithin hz.1]
  exact hBn z ⟨hz.1, closedBall_subset_closedBall hρr hz.2⟩

/-- A fixed smooth source-coordinate change transports local all-order within jets
between closed relative source domains. Its image and smoothness windows are fixed
before the derivative order. -/
theorem exists_local_jets_comp_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T O : Set ℂ} (hS : UniqueDiffOn ℝ S) (hSc : IsClosed S)
    (hT : UniqueDiffOn ℝ T) (hO : IsOpen O) {x y : ℂ} (hx : x ∈ O)
    {c : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c O) (hcx : c x = y) (hm : MapsTo c S T)
    {g : ℕ → ℂ → E}
    (hsm : ∃ R > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) (T ∩ ball y R))
    (hjets : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ T ∩ closedBall y r,
      ‖iteratedFDerivWithin ℝ k (g n) T z‖ ≤ B) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (g n ∘ c) S z‖ ≤ B := by
  classical
  obtain ⟨R, hR, hsm⟩ := hsm
  obtain ⟨r, hr, hjets⟩ := hjets
  let t := min R r / 2
  have ht : 0 < t := half_pos (lt_min hR hr)
  have htR : t ≤ R := (half_le_self (lt_min hR hr).le).trans (min_le_left _ _)
  have htr : t ≤ r := (half_le_self (lt_min hR hr).le).trans (min_le_right _ _)
  let W := O ∩ c ⁻¹' ball y t
  have hW : IsOpen W := hc.continuousOn.isOpen_inter_preimage hO isOpen_ball
  have hxW : x ∈ W := ⟨hx, by simpa only [mem_preimage, hcx] using mem_ball_self ht⟩
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW x hxW
  let D := S ∩ ball x ρ
  let V := T ∩ ball y t
  let K := S ∩ closedBall x (ρ / 2)
  have hKD : K ⊆ D := fun z hz => ⟨hz.1, closedBall_subset_ball (half_lt_self hρ) hz.2⟩
  have hK : IsCompact K := (isCompact_closedBall x (ρ / 2)).of_isClosed_subset
    (hSc.inter isClosed_closedBall) inter_subset_right
  have hKO : K ⊆ O := fun z hz => (hρW (hKD hz).2).1
  have hcD : ContDiffOn ℝ ∞ c D := hc.mono fun z hz => (hρW hz.2).1
  have hcV : MapsTo c D V := fun z hz => ⟨hm hz.1, (hρW hz.2).2⟩
  have hgV : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) V :=
    hsm.mono fun n hn => hn.mono (inter_subset_inter_right _ (ball_subset_ball htR))
  have hinner : ∀ k : ℕ, ∃ B, ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k c D z‖ ≤ B := by
    intro k
    obtain ⟨B, -, hB⟩ := (hc.of_le (m := k) (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      hO hK hKO
    refine ⟨B, Eventually.of_forall fun n z hz => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (hS.inter isOpen_ball)
      ((hc.contDiffAt (hO.mem_nhds (hKO hz))).of_le (by simp)) (hKD hz)]
    exact hB k le_rfl z hz
  choose b hb using hjets
  have houter : ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ i ≤ k, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ i (g n) V (c z)‖ ≤ B := by
    intro k
    let B := ∑ i : Fin (k + 1), max (b i) 0
    have he : ∀ᶠ n in atTop, ∀ i : Fin (k + 1), ∀ z ∈ T ∩ closedBall y r,
        ‖iteratedFDerivWithin ℝ (i : ℕ) (g n) T z‖ ≤ b i :=
      eventually_all.2 fun i => hb i
    refine ⟨B, he.mono fun n hn i hi z hz => ?_⟩
    have hcz := hcV (hKD hz)
    change ‖iteratedFDerivWithin ℝ i (g n) (T ∩ ball y t) (c z)‖ ≤ B
    rw [iteratedFDerivWithin_inter_open isOpen_ball hcz.2]
    have hbi : max (b i) 0 ≤ B :=
      Finset.single_le_sum (fun (j : Fin (k + 1)) _ => le_max_right (b j) 0)
        (Finset.mem_univ ⟨i, by omega⟩)
    exact (hn ⟨i, by omega⟩ _ ⟨hcz.1, closedBall_subset_closedBall htr
      (ball_subset_closedBall hcz.2)⟩).trans ((le_max_left _ _).trans hbi)
  have hb := exists_eventual_within_jet_bounds_comp (hS.inter isOpen_ball)
    (hT.inter isOpen_ball) hKD (Eventually.of_forall fun _ => hcD) hgV
    (Eventually.of_forall fun _ => hcV) hinner houter
  refine ⟨ρ / 2, half_pos hρ, fun k => ?_⟩
  obtain ⟨B, hB⟩ := hb k
  exact ⟨B, hB.mono fun n hn z hz => by
    have h := hn z hz
    change ‖iteratedFDerivWithin ℝ k (g n ∘ c) (S ∩ ball x ρ) z‖ ≤ B at h
    rwa [iteratedFDerivWithin_inter_open isOpen_ball (hKD hz).2] at h⟩

end JainFirst.HigherConvergence
