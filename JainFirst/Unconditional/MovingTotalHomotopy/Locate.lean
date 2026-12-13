module
import Mathlib.Topology.Separation.Connected
public import JainFirst.Unconditional.MovingTotalHomotopy.Inspect
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! A nonconstant translated reading must stay within bounded distance of a visible component along a subsequence. -/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Native.BlockG2

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
variable {M : Type} [MetricSpace M]
variable {u v : C(ChordInterval × ChordInterval,M)}
  {c : ℝ → C(ChordInterval × ChordInterval,M)} {l r : ℝ → ℝ}


open JainFirst.Unconditional.ContinuationLimitUniqueness

private theorem close_to_an_end (w : C(Square,M)) (t : CI) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ x : ℝ, B ≤ |x| →
      dist (w (chordStart,t)) (w (stripParameter x,t)) < ε ∨
      dist (w (chordFinish,t)) (w (stripParameter x,t)) < ε := by
  obtain ⟨a,ha⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atBot w) ε hε)
  obtain ⟨b,hb⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atTop w) ε hε)
  refine ⟨max (-a) b,fun x hx ↦ ?_⟩
  rcases le_abs.mp hx with h|h
  · exact .inr (hb x ((le_max_right _ _).trans h) t)
  exact .inl (ha x (by linarith [le_max_left (-a) b]) t)

theorem Tracks.locate (h : Tracks u v c l r)
    {w : C(Square,M)} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a : ℕ → ℝ} (hw : CompactReading (c ∘ s) a w)
    (hn : ∃ x y : ℝ, ∃ t : CI, w (stripParameter x,t) ≠ w (stripParameter y,t)) :
    ∃ B : ℝ, (∃ᶠ n in atTop, |a n - l (s n)| ≤ B) ∨ (∃ᶠ n in atTop, |a n - r (s n)| ≤ B) := by
  obtain ⟨x,y,t,hxy⟩ := hn
  let f (z : ℝ) := w (stripParameter z,t)
  have hc : Continuous f := w.continuous.comp (continuous_stripParameter.prodMk continuous_const)
  have hi := (isPreconnected_range hc).infinite_of_nontrivial
    ⟨f x,mem_range_self _,f y,mem_range_self _,hxy⟩
  let F : Set M := {u (chordStart,t),u (chordFinish,t),v (chordStart,t),v (chordFinish,t)}
  have hF : F.Finite :=
    (((finite_singleton _).insert _).insert _).insert _
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hi.exists_notMem_finite hF
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl (f z) hz
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨U,hU⟩ := close_to_an_end u t he
  obtain ⟨V,hV⟩ := close_to_an_end v t he
  refine ⟨max U V + |z|,?_⟩
  by_contra hfalse
  rw [not_or] at hfalse
  have hz' : Tendsto (fun n ↦ c (s n) (stripParameter (z+a n),t)) atTop (𝓝 (f z)) := by
    simpa only [stripMap,comp_apply,Prod.fst_add,Prod.snd_add,add_zero,
      projIcc_of_mem zero_le_one t.property] using hw.tendsto_at (q := (z,t.val)) t.property
  have h₀ : ∀ᶠ n in atTop, ¬ |a n - l (s n)| ≤ max U V + |z| := by
    exact not_frequently.1 hfalse.1
  have h₁ : ∀ᶠ n in atTop, ¬ |a n - r (s n)| ≤ max U V + |z| := by
    exact not_frequently.1 hfalse.2
  obtain ⟨n,hL,hR,ht,hr⟩ :=
    (h₀.and (h₁.and ((Metric.tendsto_nhds.1 hz' _ he).and (hs.eventually (h _ he))))).exists
  have outside {b : ℝ} (hb : ¬ |a n-b| ≤ max U V + |z|) : max U V ≤ |z+a n-b| := by
    have hh := abs_add_le (z+a n-b) (-z)
    rw [show z+a n-b + -z = a n-b by ring,abs_neg] at hh
    linarith
  have bad {q m : M} (hm : m ∈ F) (hd : dist m q < e)
      (hq : dist (c (s n) (stripParameter (z+a n),t)) q < e) : False := by
    apply hball (show m ∈ Metric.ball (f z) ε from ?_) hm
    rw [Metric.mem_ball]
    rw [dist_comm] at hq
    refine lt_of_le_of_lt (dist_triangle _ q _) ?_
    refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _
      (c (s n) (stripParameter (z+a n),t)) _)) ?_
    linarith [show e = ε/3 from rfl]
  rcases le_total (z+a n) (middle l r (s n)) with hm|hm
  · have hh := hr.1 _ (hm.trans (le_add_of_nonneg_right zero_le_one)) t
    rcases hU _ ((le_max_left _ _).trans (outside hL)) with hx|hx
    · exact bad (by simp [F]) hx hh
    exact bad (by simp [F]) hx hh
  have hh := hr.2 _ ((sub_le_self _ zero_le_one).trans hm) t
  rcases hV _ ((le_max_right _ _).trans (outside hR)) with hx|hx
  · exact bad (by simp [F]) hx hh
  exact bad (by simp [F]) hx hh

end JainFirst.Unconditional.MovingTotalHomotopy
