module

public import JainFirst.Floer.V5.Native.CompactnessCorners
public import JainFirst.StripEndscEnergy
import all JainFirst.StripEndEnergy
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.Polygon
import Mathlib.Topology.Sequences

/-!
# Transverse no-neck confinement and a variable-structure decay criterion

Compact boundary supports turn a uniform slice-width estimate into confinement
of an entire neck near one isolated intersection. The constants are independent
of neck length. This discharges the slice-nearness input of the NCMP confinement
lemma, leaving only the analytic width estimate.

The decay criterion below uses a coercive energy density and a local mean-value
estimate, rather than a fixed target almost complex structure. These analytic
inputs are explicit; their native time-dependent realization is still open.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer.V5_1.NativeCompactness

/-- Close points on compact/closed boundary supports lie near a genuine
intersection. The same positive tolerance works for every pair of endpoints. -/
theorem exists_endpoint_intersection_tolerance {M : Type*} [MetricSpace M]
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ L₀, ∀ y ∈ L₁, dist x y < δ →
      ∃ p ∈ L₀ ∩ L₁, dist x p < ε := by
  by_contra! h
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose x hx y hy hclose hfar using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (hpos n)
  obtain ⟨p, hp₀, σ, hσ, hp⟩ := h₀.tendsto_subseq hx
  have hsmall : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hdist : Tendsto (fun n ↦ dist (x (σ n)) (y (σ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hclose (σ n)).le)
      (hsmall.comp hσ.tendsto_atTop)
  have hp₁ : p ∈ L₁ := h₁.mem_of_tendsto (hp.congr_dist hdist)
    (Eventually.of_forall fun n ↦ hy (σ n))
  have hnear : ∀ᶠ n in atTop, dist (x (σ n)) p < ε :=
    Metric.tendsto_nhds.1 hp ε hε
  obtain ⟨n, hn⟩ := hnear.exists
  exact (hfar (σ n) p ⟨hp₀, hp₁⟩).not_gt hn

/-- A uniformly short slice between the two boundary supports is uniformly close
to one of their actual intersection points, including its interior points. -/
theorem exists_slice_intersection_tolerance {M : Type*} [MetricSpace M]
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ v : ChordInterval → M,
      v 0 ∈ L₀ → v 1 ∈ L₁ → (∀ t, dist (v t) (v 0) < δ) →
      ∃ p ∈ L₀ ∩ L₁, ∀ t, dist (v t) p < ε := by
  obtain ⟨η, hη, hnear⟩ := exists_endpoint_intersection_tolerance h₀ h₁ (half_pos hε)
  refine ⟨min η (ε / 2), lt_min hη (half_pos hε), fun v hv₀ hv₁ hwidth ↦ ?_⟩
  obtain ⟨p, hp, hclose⟩ := hnear (v 0) hv₀ (v 1) hv₁
    (by rw [dist_comm]; exact (hwidth 1).trans_le (min_le_left _ _))
  refine ⟨p, hp, fun t ↦ ?_⟩
  exact (dist_triangle _ (v 0) _).trans_lt (by
    have ht := (hwidth t).trans_le (min_le_right η (ε / 2))
    linarith)

/-- Uniformly small slices and a close initial slice confine the whole continuous
neck near the specified isolated intersection, independently of its length. -/
theorem exists_whole_neck_tolerance {M : Type*} [MetricSpace M]
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁)
    (p : ↥(L₀ ∩ L₁)) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ q : ↥(L₀ ∩ L₁), q ≠ p → 3 * ε ≤ dist (p : M) (q : M)) :
    ∃ δ > (0 : ℝ), ∀ (u : C(ℝ × ChordInterval, M)) (a b : ℝ),
      (∀ s ∈ Icc a b, u (s, 0) ∈ L₀ ∧ u (s, 1) ∈ L₁) →
      (∀ t, dist (u (a, t)) p < ε) →
      (∀ s ∈ Icc a b, ∀ t, dist (u (s, t)) (u (s, 0)) < δ) →
      ∀ s ∈ Icc a b, ∀ t, dist (u (s, t)) p < ε := by
  obtain ⟨δ, hδ, hnear⟩ := exists_slice_intersection_tolerance h₀ h₁ hε
  refine ⟨δ, hδ, fun u a b hboundary hstart hwidth ↦ ?_⟩
  apply whole_neck_near_intersection u (fun q : ↥(L₀ ∩ L₁) ↦ (q : M)) hε hsep hstart
  intro s hs
  obtain ⟨q, hq, hqt⟩ := hnear (fun t ↦ u (s, t))
    (hboundary s hs).1 (hboundary s hs).2 (hwidth s hs)
  exact ⟨⟨q, hq⟩, hqt⟩

/-- Uniformly shrinking slices on an arbitrary sequence of necks give vanishing
whole-neck oscillation around their common isolated limiting intersection.
This conclusion permits neck lengths tending to infinity at any rate. -/
theorem whole_neck_tendsto_of_slice_width {M : Type*} [MetricSpace M]
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁)
    (hdiscrete : IsDiscrete (L₀ ∩ L₁)) (p : ↥(L₀ ∩ L₁))
    (u : ℕ → C(ℝ × ChordInterval, M)) (a b : ℕ → ℝ)
    (hboundary : ∀ k s, s ∈ Icc (a k) (b k) →
      u k (s, 0) ∈ L₀ ∧ u k (s, 1) ∈ L₁)
    (hstart : TendstoUniformlyOn (fun k t ↦ u k (a k, t)) (fun _ ↦ (p : M)) atTop univ)
    (hwidth : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ s ∈ Icc (a k) (b k),
      ∀ t, dist (u k (s, t)) (u k (s, 0)) < δ) :
    ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ s ∈ Icc (a k) (b k),
      ∀ t, dist (u k (s, t)) p < ε := by
  obtain ⟨U, hU, hsingle⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.1 hdiscrete p p.property
  have hpU : (p : M) ∈ U := by
    have hp : (p : M) ∈ ({(p : M)} : Set M) := mem_singleton _
    rw [← hsingle] at hp
    exact hp.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  have hsep : ∀ q : ↥(L₀ ∩ L₁), q ≠ p → r ≤ dist (p : M) q := by
    intro q hqp
    by_contra! hqr
    have hq : (q : M) ∈ U ∩ (L₀ ∩ L₁) :=
      ⟨hball (by rwa [mem_ball, dist_comm]), q.property⟩
    rw [hsingle, mem_singleton_iff] at hq
    exact hqp (Subtype.ext hq)
  intro ε hε
  let η := min (ε / 2) (r / 3)
  have hη : 0 < η := lt_min (half_pos hε) (by positivity)
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨δ, hδ, hconfine⟩ := exists_whole_neck_tolerance h₀ h₁ p hη
    (fun q hq ↦ (by dsimp [η]; linarith [min_le_right (ε / 2) (r / 3)] :
      3 * η ≤ r).trans (hsep q hq))
  filter_upwards [hwidth δ hδ, Metric.tendstoUniformlyOn_iff.1 hstart η hη]
    with k hk hks
  have hclose := hconfine (u k) (a k) (b k) (hboundary k)
    (fun t ↦ by simpa only [dist_comm] using hks t (mem_univ _)) hk
  exact fun s hs t ↦ (hclose s hs t).trans hηε

/-- A transverse coordinate corner has exponential C¹ decay whenever its actual
area density is coercive and its derivatives satisfy the displayed local
mean-value estimate. No time-independence of the target structure is required.
Realizing these two estimates for native `pairJ` remains an analytic obligation. -/
theorem exists_cornerC1_le_exp_of_coercive_meanValue
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {σ : SymplecticForm W} {J₀ : W →L[ℝ] W}
    {u : ℝ × ℝ → W} {L₀ L₁ : Submodule ℝ W} {a c γ : ℝ}
    (hc : 0 < c) (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖)
    (hσ : ∀ v w, σ v w = -inner ℝ v (J₀ w))
    (hgap : IsStripSpectralGap J₀ L₀ L₁ γ) (hdisjoint : Disjoint L₀ L₁)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ Icc (0 : ℝ) 1))
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    {e : ℝ × ℝ → ℝ} (he : IntegrableOn e (Ici a ×ˢ Icc (0 : ℝ) 1))
    (harea : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1, e z =
      σ (fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (1, 0))
        (fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1)))
    (hcoercive : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1,
      c * ‖fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1)‖ ^ 2 ≤ e z)
    (hmean : ∃ B > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ^ 2 ≤
        B * ∫ z in Ici (s - 1) ×ˢ Icc (0 : ℝ) 1, e z) :
    0 < c * γ ∧ ∃ C > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t)‖ + ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
        C * Real.exp (-(c * γ) * s) := by
  let δ := c * γ
  have hδ : 0 < δ := mul_pos hc hgap.1
  obtain ⟨B, hB, hmean⟩ := hmean
  have hdec := stripEnd_areaTail_le_exp_of_coercive hc hJ₀ hσ hgap hL₀ hL₁
    hu hu₀ hu₁ he harea hcoercive
  let A := B * (∫ z in Ici a ×ˢ Icc (0 : ℝ) 1, e z) * Real.exp (2 * δ * (a + 1))
  have hder : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
        (Real.sqrt (max 0 A) + 1) * Real.exp (-δ * s) := by
    filter_upwards [hmean, eventually_ge_atTop (a + 1)] with s hs hsa
    intro t ht
    have h := (hs t ht).trans (mul_le_mul_of_nonneg_left
      (hdec (s - 1) (by linarith)) hB.le)
    have hexp : Real.exp (-(2 * δ) * (s - 1 - a)) =
        Real.exp (2 * δ * (a + 1)) * Real.exp (-δ * s) ^ 2 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hsq : ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ^ 2 ≤
        (Real.sqrt (max 0 A) * Real.exp (-δ * s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_max_left 0 A)]
      calc
        _ ≤ A * Real.exp (-δ * s) ^ 2 := h.trans_eq (by
          change B * ((∫ z in Ici a ×ˢ Icc (0 : ℝ) 1, e z) *
            Real.exp (-(2 * δ) * (s - 1 - a))) = _
          rw [hexp]
          dsimp only [A]
          ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _))
  exact ⟨hδ, exists_stripEnd_value_add_deriv_le_exp (by positivity)
    hdisjoint (hu.of_le (by norm_num)) hu₀ hu₁ hder⟩

open V5 in
/-- Every actual native mixed input has the uniform limit prescribed by its
literal intersection generator. This uses its existing closed-disc map. -/
theorem input_tendstoUniformly_generator
    {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : TorusPlacement E}
    (D : HybridFloerGeometry G g) (K : InteriorHamiltonians (E := E))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))
    {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z) (k : Fin n)
    (hmixed : V2.decoration (X k.castSucc) ≠ V2.decoration (X k.succ)) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦
      closedExtension (u.val.map (u.val.shape.leaf k).1)
        (((polygonData D K _ (X ∘ u.val.shape.position (u.val.shape.leaf k).1)
          (u.val.domain (u.val.shape.leaf k).1)).endChart
            (u.val.shape.leaf k).2.succ).toFun (s, t)))
      (fun _ ↦ generatorPoint G φ g D.morse (x k)) atTop univ := by
  have h := component_tendstoUniformly_corner (u.val.domain (u.val.shape.leaf k).1)
    (u.val.shape.leaf k).2.succ
    ((polygonData D K _ (X ∘ u.val.shape.position (u.val.shape.leaf k).1)
      (u.val.domain (u.val.shape.leaf k).1)).endChart (u.val.shape.leaf k).2.succ)
    (u.val.map (u.val.shape.leaf k).1)
  simp only [Fin.succ_ne_zero, decide_false, endFilter, Bool.false_eq_true] at h
  change TendstoUniformlyOn _
    (fun _ ↦ u.val.mark ⟨(u.val.shape.leaf k).1, (u.val.shape.leaf k).2.succ⟩) atTop univ at h
  rwa [input_mark_eq_generator D K φ F u k hmixed] at h

end JainFirst.Floer.V5_1.NativeCompactness
