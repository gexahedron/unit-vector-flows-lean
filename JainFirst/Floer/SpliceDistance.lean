module

public import JainFirst.Floer.StripParameterTopology
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform distance from a corrected splice to its two profiles

The common chord is a path. Coordinates and their inverse need only be
continuous uniformly in time along this path. The correction estimate is
on the final physical map, including a shear if one is present.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.Floer.Splice

set_option autoImplicit false
set_option maxHeartbeats 850000

local notation "T" => ChordInterval

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} {p : Filter X}

/-- Read a profile in the physical length coordinate with centre `a`. -/
def profile (u : C(T × T, M)) (a s : ℝ) (t : T) : M :=
  u (stripParameter (s - a), t)

/-- The chart straightens the whole chord to zero. No continuity of the
cutoffs or of the chart extensions away from the tube is required. -/
structure Tube (c : T → M) (E : Type) [NormedAddCommGroup E] where
  coord : T → M → E
  restore : T → E → M
  small : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ t x,
    dist (c t) x < δ → ‖coord t x‖ < ε
  close : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ t v,
    ‖v‖ < δ → dist (restore t v) (c t) < ε

private theorem uniform_at_graph {A B : Type} [MetricSpace A] [MetricSpace B]
    (x : C(T, A)) (f : T → A → B)
    (hf : ∀ t, ContinuousAt (Function.uncurry f) (t, x t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t z, dist (x t) z < δ → dist (f t z) (f t (x t)) < ε := by
  let G (t : T) := (t, x t)
  have hc : IsCompact (range G) := isCompact_range (continuous_id.prodMk x.continuous)
  have h := hc.uniformContinuousAt_of_continuousAt (Function.uncurry f)
    (by rintro _ ⟨t, rfl⟩; exact hf t) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp h
  refine ⟨δ, hδ, fun t z hz ↦ ?_⟩
  rw [dist_comm]
  have hz' : dist (t, x t) (t, z) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hz
  exact hd hz' (show (t, x t) ∈ range G from ⟨t, rfl⟩)

/-- Joint continuity just at the chord and at the zero section suffices.
This also applies to local charts extended arbitrarily off their domains. -/
def Tube.ofContinuous (c : C(T, M)) (F : T → M → E) (G : T → E → M)
    (hF : ∀ t, ContinuousAt (Function.uncurry F) (t, c t))
    (hG : ∀ t, ContinuousAt (Function.uncurry G) (t, 0))
    (hzero : ∀ t, F t (c t) = 0) (hback : ∀ t, G t 0 = c t) : Tube c E where
  coord := F
  restore := G
  small := by
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := uniform_at_graph c F hF hε
    exact ⟨δ, hδ, fun t z hz ↦ by simpa only [hzero, dist_zero_right] using hd t z hz⟩
  close := by
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := uniform_at_graph (0 : C(T, E)) G hG hε
    refine ⟨δ, hδ, fun t v hv ↦ ?_⟩
    rw [← hback]
    exact hd t v (by change dist (0 : E) v < δ; rwa [dist_zero_left])

variable {c : T → M} {u v : C(T × T, M)} {l r m : X → ℝ}
    {g w : X → ℝ → T → M}

private theorem mix_close (P : Tube c E) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : T) (x y : M) (a b : ℝ),
      dist (c t) x < δ → dist (c t) y < δ → |a| ≤ B → |b| ≤ B →
      dist (P.restore t (a • P.coord t x + b • P.coord t y)) (c t) < ε := by
  obtain ⟨η, hη, hd⟩ := P.close ε hε
  obtain ⟨δ, hδ, hf⟩ := P.small (η / 2 / B) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro t x y a b hx hy ha hb
  have bound (z : M) (d : ℝ) (hz : dist (c t) z < δ) (hg : |d| ≤ B) :
      ‖d • P.coord t z‖ < η / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans_lt
      ((mul_comm _ _).trans_lt ((lt_div_iff₀ hB).mp (hf t z hz)))
  exact hd _ _ ((norm_add_le _ _).trans_lt
    ((add_lt_add (bound x a hx ha) (bound y b hy hb)).trans_eq (add_halves η)))

/-- The left and right errors are small simultaneously, including the cut.
The two cutoffs on the band may depend on both length and time. -/
theorem half_strip_limits
    (hu : ∀ t, u (chordFinish, t) = c t) (hv : ∀ t, v (chordStart, t) = c t)
    (hl : Tendsto (fun n ↦ m n - l n) p atTop)
    (hr : Tendsto (fun n ↦ r n - m n) p atTop)
    (P : Tube c E) (W B : ℝ) (hB : 0 < B)
    (hL : ∀ᶠ n in p, ∀ s < m n - W, ∀ t, w n s t = profile u (l n) s t)
    (hR : ∀ᶠ n in p, ∀ s > m n + W, ∀ t, w n s t = profile v (r n) s t)
    (hband : ∀ᶠ n in p, ∀ s ∈ Icc (m n - W) (m n + W), ∀ t, ∃ a b : ℝ,
      |a| ≤ B ∧ |b| ≤ B ∧ w n s t =
        P.restore t (a • P.coord t (profile u (l n) s t) +
          b • P.coord t (profile v (r n) s t)))
    (hW : 0 ≤ W)
    (hc : ∀ ε > 0, ∀ᶠ n in p, ∀ s t, dist (g n s t) (w n s t) < ε) :
    ∀ ε > 0, ∀ᶠ n in p,
      (∀ s ≤ m n, ∀ t, dist (g n s t) (profile u (l n) s t) < ε) ∧
      (∀ s ≥ m n, ∀ t, dist (g n s t) (profile v (r n) s t) < ε) := by
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := mix_close P hB (show 0 < ε / 3 by positivity)
  have hmin : 0 < min δ (ε / 3) := lt_min hδ (by positivity)
  obtain ⟨L, hleft⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atTop u) _ hmin)
  obtain ⟨R, hright⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atBot v) _ hmin)
  filter_upwards [hL, hR, hband, hc (ε / 3) (by positivity),
    hl.eventually (eventually_ge_atTop (L + W)),
    hr.eventually (eventually_ge_atTop (W - R))] with n hn hn' hb hg ha ha'
  change L + W ≤ m n - l n at ha
  change W - R ≤ r n - m n at ha'
  have band (s : ℝ) (hs : s ∈ Icc (m n - W) (m n + W)) (t : T) :
      dist (g n s t) (profile u (l n) s t) < ε ∧
      dist (g n s t) (profile v (r n) s t) < ε := by
    obtain ⟨a, b, hab, hbb, he⟩ := hb s hs t
    have hu' := hleft (s - l n) (by linarith [hs.1]) t
    have hv' := hright (s - r n) (by linarith [hs.2]) t
    rw [hu, lt_min_iff] at hu'
    rw [hv, lt_min_iff] at hv'
    have hw : dist (w n s t) (c t) < ε / 3 := by
      rw [he]
      exact hm t _ _ a b hu'.1 hv'.1 hab hbb
    have hgc := (dist_triangle _ _ _).trans_lt (add_lt_add (hg s t) hw)
    constructor
    · exact (dist_triangle _ _ _).trans_lt
        ((add_lt_add hgc hu'.2).trans_eq (by ring))
    · exact (dist_triangle _ _ _).trans_lt
        ((add_lt_add hgc hv'.2).trans_eq (by ring))
  constructor
  · intro s hs t
    by_cases h : s < m n - W
    · rw [← hn s h t]
      exact (hg s t).trans (by linarith)
    exact (band s ⟨le_of_not_gt h, by linarith⟩ t).1
  · intro s hs t
    by_cases h : m n + W < s
    · rw [← hn' s h t]
      exact (hg s t).trans (by linarith)
    exact (band s ⟨by linarith, le_of_not_gt h⟩ t).2

/-- The actual supremum over one side of the physical cut. -/
def errorOn (w : ℝ → T → M) (u : C(T × T, M)) (a : ℝ) (S : Set ℝ) : ℝ :=
  sSup {d : ℝ | ∃ s ∈ S, ∃ t, d = dist (w s t) (profile u a s t)}

private theorem errorOn_bounds {U : ℝ → T → M} {a : ℝ} {S : Set ℝ}
    (hne : S.Nonempty) {ε : ℝ}
    (h : ∀ s ∈ S, ∀ t, dist (U s t) (profile u a s t) < ε) :
    0 ≤ errorOn U u a S ∧ errorOn U u a S ≤ ε := by
  obtain ⟨s, hs⟩ := hne
  let D := {d : ℝ | ∃ z ∈ S, ∃ t, d = dist (U z t) (profile u a z t)}
  have hb : ∀ d ∈ D, d ≤ ε := by
    rintro _ ⟨z, hz, t, rfl⟩
    exact (h z hz t).le
  have hm : dist (U s 0) (profile u a s 0) ∈ D := ⟨s, hs, 0, rfl⟩
  exact ⟨dist_nonneg.trans (le_csSup ⟨ε, hb⟩ hm), csSup_le ⟨_, hm⟩ hb⟩

/-- Both suprema are taken on closed half-strips. The simultaneous
bounds above ensure the suprema exist on a tail, even for noncompact M. -/
theorem splice_distance
    (hu : ∀ t, u (chordFinish, t) = c t) (hv : ∀ t, v (chordStart, t) = c t)
    (hl : Tendsto (fun n ↦ m n - l n) p atTop)
    (hr : Tendsto (fun n ↦ r n - m n) p atTop)
    (P : Tube c E) (W B : ℝ) (hB : 0 < B)
    (hL : ∀ᶠ n in p, ∀ s < m n - W, ∀ t, w n s t = profile u (l n) s t)
    (hR : ∀ᶠ n in p, ∀ s > m n + W, ∀ t, w n s t = profile v (r n) s t)
    (hband : ∀ᶠ n in p, ∀ s ∈ Icc (m n - W) (m n + W), ∀ t, ∃ a b : ℝ,
      |a| ≤ B ∧ |b| ≤ B ∧ w n s t =
        P.restore t (a • P.coord t (profile u (l n) s t) +
          b • P.coord t (profile v (r n) s t)))
    (hW : 0 ≤ W)
    (hc : ∀ ε > 0, ∀ᶠ n in p, ∀ s t, dist (g n s t) (w n s t) < ε) :
    Tendsto (fun n ↦ errorOn (g n) u (l n) (Iic (m n)) +
      errorOn (g n) v (r n) (Ici (m n))) p (𝓝 0) := by
  have h := half_strip_limits hu hv hl hr P W B hB hL hR hband hW hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 3) (by positivity)] with n hn
  obtain ⟨ha, ha'⟩ := errorOn_bounds (nonempty_Iic (a := m n)) hn.1
  obtain ⟨hb, hb'⟩ := errorOn_bounds (nonempty_Ici (a := m n)) hn.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg ha hb)]
  linarith

end JainFirst.Floer.Splice
