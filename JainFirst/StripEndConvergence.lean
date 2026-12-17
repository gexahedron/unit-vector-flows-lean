module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Vanishing energy tails and the topology of strip ends

An integrable density has vanishing energy on either tail. If the vertical slices shrink
uniformly towards their lower endpoints, compactness gives a cluster point in the
intersection of the boundary conditions. Continuity of the lower edge and isolation of
the intersection prevent the tail from moving between different cluster points.
-/

public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace JainFirst

/-- Both tails of the integral of an integrable density on the closed unit strip tend to zero. -/
theorem tendsto_stripTailIntegrals_zero {e : ℝ × ℝ → ℝ}
    (he : IntegrableOn e (univ ×ˢ Icc (0 : ℝ) 1)) :
    Tendsto (fun s : ℝ ↦ ∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, e z) atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ ↦ ∫ z in Iic s ×ˢ Icc (0 : ℝ) 1, e z) atBot (𝓝 0) := by
  change Integrable e ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Icc (0 : ℝ) 1)) at he
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at he
  have hr {A : Set ℝ} :
      ∫ z in A ×ˢ Icc (0 : ℝ) 1, e z = ∫ r in A, ∫ t in Icc (0 : ℝ) 1, e (r, t) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod _ (he.mono_measure (Measure.prod_mono (Measure.restrict_le_self) le_rfl))
  simpa only [hr, id_eq] using And.intro
    (tendsto_integral_Ici_zero (f := fun r ↦ ∫ t in Icc (0 : ℝ) 1, e (r, t)) tendsto_id)
    (tendsto_integral_Iic_zero (f := fun r ↦ ∫ t in Icc (0 : ℝ) 1, e (r, t)) tendsto_id)

private theorem mem_closed_of_stripEndpoint_cluster {M : Type*} [MetricSpace M]
    {u : ℝ × ℝ → M} {L : Set M} (hL : IsClosed L) (h₁ : ∀ s, u (s, 1) ∈ L)
    (hwidth : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s, t)) (u (s, 0)) < ε)
    {x : M} (hx : MapClusterPt x atTop fun s ↦ u (s, 0)) : x ∈ L := by
  by_contra hxL
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hL.isOpen_compl x hxL
  have hnear := mapClusterPt_iff_frequently.mp hx (ball x (ε / 2))
    (ball_mem_nhds _ (half_pos hε))
  obtain ⟨s, hs, hsmall⟩ := (hnear.and_eventually (hwidth _ (half_pos hε))).exists
  have hdist : dist (u (s, 1)) x < ε :=
    (dist_triangle _ (u (s, 0)) _).trans_lt (by
      rw [mem_ball] at hs
      have := hsmall 1 ⟨zero_le_one, le_rfl⟩
      linarith)
  exact (hball (mem_ball.mpr hdist)) (h₁ s)

/-- Uniformly shrinking slices converge at the positive end to a point in the boundary
intersection, provided the lower boundary is compact, the upper boundary is closed and the
intersection is discrete. This is the topological step after the analytic slice estimate. -/
theorem exists_strip_tendstoUniformlyOn_atTop_of_sliceWidth {M : Type*} [MetricSpace M]
    {u : ℝ × ℝ → M} {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁)
    (hdiscrete : IsDiscrete (L₀ ∩ L₁))
    (hline : Continuous (fun s : ℝ ↦ u (s, 0)))
    (hu₀ : ∀ s, u (s, 0) ∈ L₀) (hu₁ : ∀ s, u (s, 1) ∈ L₁)
    (hwidth : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s, t)) (u (s, 0)) < ε) :
    ∃ x ∈ L₀ ∩ L₁,
      TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ x) atTop (Icc (0 : ℝ) 1) := by
  obtain ⟨x, hx₀, hx⟩ := h₀.exists_mapClusterPt_of_frequently
    (Frequently.of_forall (f := atTop) hu₀)
  have hxL : x ∈ L₀ ∩ L₁ := ⟨hx₀, mem_closed_of_stripEndpoint_cluster h₁ hu₁ hwidth hx⟩
  obtain ⟨U, hU, hsingle'⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp hdiscrete x hxL
  have hsingle : (L₀ ∩ L₁) ∩ U = {x} := (inter_comm _ _).trans hsingle'
  have hxU : x ∈ U := by
    have : x ∈ ({x} : Set M) := mem_singleton _
    rw [← hsingle] at this
    exact this.2
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU _ hxU
  have hf : Tendsto (fun s : ℝ ↦ u (s, 0)) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let r := min (ε / 2) (R / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos hR)
    have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
    have hav : ∀ᶠ s : ℝ in atTop, u (s, 0) ∉ sphere x r := by
      by_contra hav
      have hfreq : ∃ᶠ s : ℝ in atTop, u (s, 0) ∈ L₀ ∩ sphere x r := by
        apply (not_eventually.mp hav).mono
        intro s hs
        exact ⟨hu₀ s, not_not.mp hs⟩
      have hcompact : IsCompact (L₀ ∩ sphere x r) := h₀.inter_right isClosed_sphere
      obtain ⟨y, hy, hycl⟩ := hcompact.exists_mapClusterPt_of_frequently hfreq
      have hyL : y ∈ L₀ ∩ L₁ :=
        ⟨hy.1, mem_closed_of_stripEndpoint_cluster h₁ hu₁ hwidth hycl⟩
      have hyU : y ∈ U := hRU (mem_ball.mpr ((mem_sphere.mp hy.2).trans_lt hrR))
      have hyx : y = x := by
        have : y ∈ (L₀ ∩ L₁) ∩ U := ⟨hyL, hyU⟩
        rw [hsingle] at this
        exact mem_singleton_iff.mp this
      have hzr : (0 : ℝ) = r := by simpa only [hyx, dist_self] using mem_sphere.mp hy.2
      exact hr.ne hzr
    obtain ⟨a, ha⟩ := eventually_atTop.mp hav
    obtain ⟨b, hb, hab⟩ := ((mapClusterPt_iff_frequently.mp hx (ball x r)
      (ball_mem_nhds _ hr)).and_eventually (eventually_ge_atTop a)).exists
    filter_upwards [eventually_ge_atTop b] with s hs
    have hd : dist (u (s, 0)) x < r := by
      by_contra! hlarge
      obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hs
        ((hline.dist continuous_const).continuousOn) (show r ∈
          Icc (dist (u (b, 0)) x) (dist (u (s, 0)) x) from ⟨(mem_ball.mp hb).le, hlarge⟩)
      exact ha v (hab.trans hv.1) (mem_sphere.mpr heq)
    exact hd.trans hrε
  refine ⟨x, hxL, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [hwidth _ (half_pos hε), Metric.tendsto_nhds.mp hf _ (half_pos hε)]
    with s hw hs t ht
  rw [dist_comm]
  exact (dist_triangle _ (u (s, 0)) _).trans_lt (by linarith [hw t ht])

/-- The same shrinking-slice criterion gives a limit at the negative end. -/
theorem exists_strip_tendstoUniformlyOn_atBot_of_sliceWidth {M : Type*} [MetricSpace M]
    {u : ℝ × ℝ → M} {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁)
    (hdiscrete : IsDiscrete (L₀ ∩ L₁))
    (hline : Continuous (fun s : ℝ ↦ u (s, 0)))
    (hu₀ : ∀ s, u (s, 0) ∈ L₀) (hu₁ : ∀ s, u (s, 1) ∈ L₁)
    (hwidth : ∀ ε > 0, ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s, t)) (u (s, 0)) < ε) :
    ∃ x ∈ L₀ ∩ L₁,
      TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ x) atBot (Icc (0 : ℝ) 1) := by
  let v : ℝ × ℝ → M := fun z ↦ u (-z.1, z.2)
  obtain ⟨x, hx, hlim⟩ := exists_strip_tendstoUniformlyOn_atTop_of_sliceWidth (u := v)
    h₀ h₁ hdiscrete (hline.comp continuous_neg) (fun s ↦ hu₀ (-s)) (fun s ↦ hu₁ (-s))
    (fun ε hε ↦ tendsto_neg_atTop_atBot.eventually (hwidth ε hε))
  refine ⟨x, hx, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  simpa only [v, neg_neg] using
    tendsto_neg_atBot_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hlim ε hε)

/-- Uniform limits at both ends give a continuous compactification of the strip. The two
vertical sides of the compactified domain are constant. -/
theorem exists_continuous_stripCompactification {M : Type*} [MetricSpace M]
    {u : ℝ × ℝ → M} {xMinus xPlus : M} (hu : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) 1))
    (hMinus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xMinus) atBot (Icc (0 : ℝ) 1))
    (hPlus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xPlus) atTop (Icc (0 : ℝ) 1)) :
    ∃ v : C(EReal × Icc (0 : ℝ) 1, M),
      (∀ s : ℝ, ∀ t, v (s, t) = u (s, t)) ∧
        (∀ t, v (⊥, t) = xMinus) ∧ (∀ t, v (⊤, t) = xPlus) := by
  classical
  let D := EReal × Icc (0 : ℝ) 1
  let v (z : D) := if z.1 = ⊥ then xMinus else if z.1 = ⊤ then xPlus else u (z.1.toReal, z.2)
  have hD : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    change Tendsto v (𝓝 z) (𝓝 (v z))
    by_cases ht : z.1 = ⊤
    · rw [show v z = xPlus by simp [v, ht]]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨s, hs⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hPlus ε hε)
      have hsz : (s : EReal) < z.1 := by simpa only [ht] using EReal.coe_lt_top s
      have hnear : ∀ᶠ w : D in 𝓝 z, (s : EReal) < w.1 :=
        (continuous_fst.tendsto z).eventually (lt_mem_nhds hsz)
      filter_upwards [hnear] with w hw
      have hbot : w.1 ≠ ⊥ := ne_bot_of_gt hw
      by_cases hwtop : w.1 = ⊤
      · simpa [v, hwtop] using hε
      have hsw : s ≤ w.1.toReal := by
        rw [← EReal.coe_toReal hwtop hbot] at hw
        exact (EReal.coe_lt_coe_iff.mp hw).le
      rw [show v w = u (w.1.toReal, w.2) by simp [v, hbot, hwtop], dist_comm]
      exact hs w.1.toReal hsw w.2 w.2.property
    by_cases hb : z.1 = ⊥
    · rw [show v z = xMinus by simp [v, hb]]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨s, hs⟩ := eventually_atBot.mp (Metric.tendstoUniformlyOn_iff.mp hMinus ε hε)
      have hzs : z.1 < (s : EReal) := by simpa only [hb] using EReal.bot_lt_coe s
      have hnear : ∀ᶠ w : D in 𝓝 z, w.1 < (s : EReal) :=
        (continuous_fst.tendsto z).eventually (gt_mem_nhds hzs)
      filter_upwards [hnear] with w hw
      by_cases hbot : w.1 = ⊥
      · simpa [v, hbot] using hε
      have hwtop : w.1 ≠ ⊤ := ne_top_of_lt hw
      have hsw : w.1.toReal ≤ s := by
        rw [← EReal.coe_toReal hwtop hbot] at hw
        exact (EReal.coe_lt_coe_iff.mp hw).le
      rw [show v w = u (w.1.toReal, w.2) by simp [v, hbot, hwtop], dist_comm]
      exact hs w.1.toReal hsw w.2 w.2.property
    let f : D → ℝ × ℝ := fun w ↦ (w.1.toReal, w.2)
    have hf : ContinuousAt f z := by
      change Tendsto f (𝓝 z) (𝓝 (z.1.toReal, (z.2 : ℝ)))
      have htarget : 𝓝 (z.1.toReal, (z.2 : ℝ)) = 𝓝 z.1.toReal ×ˢ 𝓝 (z.2 : ℝ) := nhds_prod_eq
      rw [htarget]
      exact ((EReal.tendsto_toReal ht hb).comp continuous_fst.continuousAt).prodMk
        ((continuous_subtype_val.comp continuous_snd).continuousAt)
    have hf' : Tendsto f (𝓝 z) (𝓝[univ ×ˢ Icc (0 : ℝ) 1] f z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf, Eventually.of_forall
        (fun w ↦ ⟨mem_univ _, w.2.property⟩)⟩
    have hne (w : EReal) (hw : z.1 ≠ w) : ∀ᶠ y : D in 𝓝 z, y.1 ≠ w :=
      (continuous_fst.tendsto z).eventually (compl_singleton_mem_nhds_iff.mpr hw)
    have hv : (u ∘ f) =ᶠ[𝓝 z] v := by
      filter_upwards [hne ⊥ hb, hne ⊤ ht] with y hyMinus hyPlus
      simp [v, f, hyMinus, hyPlus]
    rw [show v z = u (f z) by simp [v, f, hb, ht]]
    exact ((hu (f z) ⟨mem_univ _, z.2.property⟩).tendsto.comp hf').congr' hv
  refine ⟨⟨v, hD⟩, ?_, ?_, ?_⟩ <;> intros <;> simp [v]

end JainFirst
