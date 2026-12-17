module

public import JainFirst.StripGluingPreglue
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Smooth pregluing in a common boundary chart

Uniform convergence of the two ends makes a buffered neck lie in any prescribed chart at
their common limit. The affine pregluing then lies in its target. This proves smoothness of
the manifold pregluing, including the two seams, and preserves both flattened boundaries.
Only convergence, smoothness, and the specified chart are assumed; the neck image conditions
are conclusions. No Fredholm realization or nonlinear correction is asserted in this file.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open TauCeti.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

private abbrev band : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
private abbrev neck : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M]

omit [NormedSpace ℝ V] in
/-- Both translated ends lie in a common chart, with arbitrarily small coordinate values,
uniformly on a buffered neck. The buffer includes the two pregluing seams. -/
theorem eventually_commonChart_neck (ψ : OpenPartialHomeomorph M V) {u v : ℝ × ℝ → M}
    {a : M} (ha : a ∈ ψ.source) (hzero : ψ a = 0)
    (hu : Tendsto u (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a))
    (hv : Tendsto v (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1,
      u (z + (R, 0)) ∈ ψ.source ∧ v (z - (R, 0)) ∈ ψ.source ∧
        ‖ψ (u (z + (R, 0)))‖ < ε ∧ ‖ψ (v (z - (R, 0)))‖ < ε := by
  have hnhds : {x | x ∈ ψ.source ∧ ‖ψ x‖ < ε} ∈ 𝓝 a := by
    change ψ.source ∩ {x | ‖ψ x‖ < ε} ∈ 𝓝 a
    apply inter_mem (ψ.open_source.mem_nhds ha)
    have h := (ψ.continuousAt ha).norm.eventually (gt_mem_nhds (by simpa [hzero] using hε))
    exact h
  obtain ⟨su, hsu⟩ := eventually_atTop.mp
    (eventually_prod_principal_iff.mp (hu.eventually hnhds))
  obtain ⟨sv, hsv⟩ := eventually_atBot.mp
    (eventually_prod_principal_iff.mp (hv.eventually hnhds))
  filter_upwards [eventually_ge_atTop (max (su + 2) (2 - sv))] with R hR
  intro z hz
  have hu' := hsu (z.1 + R) (by
    have := (le_max_left (su + 2) (2 - sv)).trans hR
    linarith [hz.1.1]) z.2 hz.2
  have hv' := hsv (z.1 - R) (by
    have := (le_max_right (su + 2) (2 - sv)).trans hR
    linarith [hz.1.2]) z.2 hz.2
  have hzu : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  have hzv : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  rw [hzu, hzv]
  exact ⟨hu'.1, hv'.1, hu'.2, hv'.2⟩

/-- The buffered affine neck eventually lies in the target of the common centered chart. -/
theorem eventually_commonChart_preglue_mem_target (ψ : OpenPartialHomeomorph M V)
    {u v : ℝ × ℝ → M} {a : M} (ha : a ∈ ψ.source) (hzero : ψ a = 0)
    (hu : Tendsto u (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a))
    (hv : Tendsto v (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a)) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1,
      u (z + (R, 0)) ∈ ψ.source ∧ v (z - (R, 0)) ∈ ψ.source ∧
        preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R z ∈ ψ.target := by
  have h₀ : (0 : V) ∈ ψ.target := hzero ▸ ψ.map_source ha
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds h₀)
  filter_upwards [eventually_commonChart_neck ψ ha hzero hu hv (half_pos hε)] with R hR
  intro z hz
  have h := hR z hz
  refine ⟨h.1, h.2.1, hball ?_⟩
  rw [mem_ball_zero_iff]
  have hn := norm_preglue_sub_le (x := fun _ ↦ (0 : V)) (u := ψ ∘ u) (v := ψ ∘ v)
    (R := R) (z := z)
  simp only [comp_apply, sub_zero] at hn
  linarith [h.2.2.1, h.2.2.2]

private theorem chartPreglue_eq_inverse (ψ : OpenPartialHomeomorph M V)
    (u v : ℝ × ℝ → M) {R : ℝ} {z : ℝ × ℝ}
    (hu : u (z + (R, 0)) ∈ ψ.source) (hv : v (z - (R, 0)) ∈ ψ.source) :
    chartPreglue ψ u v R z = ψ.symm (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R z) := by
  by_cases hl : z.1 ≤ -1
  · rw [chartPreglue_left ψ u v hl, preglue_of_le_neg_one hl, comp_apply, ψ.left_inv hu]
  by_cases hr : 1 ≤ z.1
  · rw [chartPreglue_right ψ u v hr, preglue_of_one_le hr, comp_apply, ψ.left_inv hv]
  simp only [chartPreglue, ite_eq_right hl, ite_eq_right hr]

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Buffered source and target conditions suffice for smoothness across the pregluing seams.
The hypotheses involve only the fixed common chart and the values of the two strips. -/
theorem contMDiffOn_chartPreglue
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u v : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u (univ ×ˢ Icc (0 : ℝ) 1))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ v (univ ×ˢ Icc (0 : ℝ) 1)) (R : ℝ)
    (hneck : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1,
      u (z + (R, 0)) ∈ ψ.source ∧ v (z - (R, 0)) ∈ ψ.source ∧
        preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R z ∈ ψ.target) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (chartPreglue ψ.toOpenPartialHomeomorph u v R) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have huR : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z ↦ u (z + (R, 0))) band :=
    hu.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)
  have hvR : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z ↦ v (z - (R, 0))) band :=
    hv.comp (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)
  have hsub : neck ⊆ band := prod_mono (subset_univ _) le_rfl
  have huψ : ContDiffOn ℝ ∞ (fun z ↦ ψ (u (z + (R, 0)))) neck :=
    (ψ.contMDiffOn.comp (huR.mono hsub) fun z hz ↦ (hneck z hz).1).contDiffOn
  have hvψ : ContDiffOn ℝ ∞ (fun z ↦ ψ (v (z - (R, 0)))) neck :=
    (ψ.contMDiffOn.comp (hvR.mono hsub) fun z hz ↦ (hneck z hz).2.1).contDiffOn
  have hw : ContDiffOn ℝ ∞ (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R) neck := by
    have heq : preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R = fun z ↦
        pregluingCutoff z.1 • ψ (u (z + (R, 0))) +
          pregluingCutoff (-z.1) • ψ (v (z - (R, 0))) := by
      funext z
      simp only [preglue, comp_apply, sub_zero, zero_add]
    rw [heq]
    apply (((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn.smul huψ).add
      ((contDiff_pregluingCutoff.comp contDiff_fst.neg).contDiffOn.smul hvψ)).congr
    intro z _
    rfl
  have hinv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z ↦ ψ.symm (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R z)) neck :=
    ψ.symm.contMDiffOn.comp hw.contMDiffOn fun z hz ↦ (hneck z hz).2.2
  intro z hz
  by_cases hl : z.1 < -1
  · apply (huR z hz).congr_of_eventuallyEq_of_mem ?_ hz
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((continuous_fst.continuousAt.eventually_lt continuousAt_const hl).mono fun w hw ↦
        chartPreglue_left ψ.toOpenPartialHomeomorph u v hw.le)
  by_cases hr : 1 < z.1
  · apply (hvR z hz).congr_of_eventuallyEq_of_mem ?_ hz
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((continuousAt_const.eventually_lt continuous_fst.continuousAt hr).mono fun w hw ↦
        chartPreglue_right ψ.toOpenPartialHomeomorph u v hw.le)
  have hzN : z ∈ neck := ⟨⟨by linarith, by linarith⟩, hz.2⟩
  have hlocal : neck ∈ 𝓝[band] z := by
    apply mem_of_superset
      (inter_mem (mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (by linarith : -2 < z.1) (by linarith : z.1 < 2))))
        self_mem_nhdsWithin)
    intro w hw
    exact ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.2⟩
  have h := (hinv z hzN).congr (fun w hw ↦
    chartPreglue_eq_inverse ψ.toOpenPartialHomeomorph u v (hneck w hw).1 (hneck w hw).2.1)
    (chartPreglue_eq_inverse ψ.toOpenPartialHomeomorph u v
      (hneck z hzN).1 (hneck z hzN).2.1)
  exact h.mono_of_mem_nhdsWithin hlocal

/-- Smooth strips with a common limit have an eventually smooth manifold pregluing in any
centered smooth chart at that limit. All seam image hypotheses are discharged by convergence. -/
theorem eventually_contMDiffOn_chartPreglue
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u v : ℝ × ℝ → M} {a : M}
    (ha : a ∈ ψ.source) (hzero : ψ a = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u (univ ×ˢ Icc (0 : ℝ) 1))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ v (univ ×ˢ Icc (0 : ℝ) 1))
    (hlimu : Tendsto u (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a))
    (hlimv : Tendsto v (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a)) :
    ∀ᶠ R : ℝ in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (chartPreglue ψ.toOpenPartialHomeomorph u v R) (univ ×ˢ Icc (0 : ℝ) 1) :=
  (eventually_commonChart_preglue_mem_target ψ.toOpenPartialHomeomorph ha hzero hlimu hlimv).mono
    fun R hR ↦ contMDiffOn_chartPreglue ψ hu hv R hR

end Smooth

/-- Pregluing eventually preserves both boundary labels in a common flattened chart.
The chart image conditions on the neck follow from the two uniform end limits. -/
theorem eventually_chartPreglue_boundary (ψ : OpenPartialHomeomorph M V)
    {u v : ℝ × ℝ → M} {a : M} (ha : a ∈ ψ.source) (hzero : ψ a = 0)
    (hlimu : Tendsto u (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a))
    (hlimv : Tendsto v (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a))
    (L₀ L₁ : Set M) (P₀ P₁ : Submodule ℝ V)
    (hflat₀ : ψ.IsImage L₀ P₀) (hflat₁ : ψ.IsImage L₁ P₁)
    (hu₀ : ∀ s, u (s, 0) ∈ L₀) (hu₁ : ∀ s, u (s, 1) ∈ L₁)
    (hv₀ : ∀ s, v (s, 0) ∈ L₀) (hv₁ : ∀ s, v (s, 1) ∈ L₁) :
    ∀ᶠ R : ℝ in atTop, (∀ s, chartPreglue ψ u v R (s, 0) ∈ L₀) ∧
      ∀ s, chartPreglue ψ u v R (s, 1) ∈ L₁ := by
  filter_upwards [eventually_commonChart_preglue_mem_target ψ ha hzero hlimu hlimv]
    with R hR
  have hboundary (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (L : Set M) (P : Submodule ℝ V)
      (hflat : ψ.IsImage L P) (hu : ∀ s, u (s, t) ∈ L) (hv : ∀ s, v (s, t) ∈ L) :
      ∀ s, chartPreglue ψ u v R (s, t) ∈ L := by
    apply chartPreglue_boundary ψ u v P L R t hu hv
    · intro y hy hP
      apply (hflat (ψ.map_target hy)).mp
      rw [ψ.right_inv hy]
      exact hP
    · intro s hs
      exact (hR (s, t) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht⟩).2.2
    · intro s hs
      have h := (hR (s, t) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht⟩).1
      simp only [Prod.mk_add_mk, add_zero] at h
      change ψ (u (s + R, t)) ∈ (P : Set V)
      exact (hflat h).mpr (by simpa using hu (s + R))
    · intro s hs
      have h := (hR (s, t) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht⟩).2.1
      simp only [Prod.mk_sub_mk, sub_zero] at h
      change ψ (v (s - R, t)) ∈ (P : Set V)
      exact (hflat h).mpr (by simpa using hv (s - R))
  exact ⟨hboundary 0 (by simp) L₀ P₀ hflat₀ hu₀ hv₀,
    hboundary 1 (by simp) L₁ P₁ hflat₁ hu₁ hv₁⟩

end JainFirst.StripGluing
