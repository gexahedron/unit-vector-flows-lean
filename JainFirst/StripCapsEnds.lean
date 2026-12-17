module

public import JainFirst.StripCapsChart
public import JainFirst.StripEndsc
public import JainFirst.StripEndsbConvergence

/-!
# Vanishing smooth caps at both ends of a finite-energy strip

The simultaneous Darboux charts and exponential C¹ decay give actual smooth manifold caps
at every sufficiently distant slice of either end. Their horizontal curves stay on the two
Lagrangians, their centre sides are constant at the asymptotic intersections, and their
attaching sides are the flattened strip slices. Their symplectic areas tend to zero.

These are the individual end caps. Gluing them and the strip window into smooth labelled
squares, and comparing those squares to the compactified strip class, are separate steps.
-/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

section Chart

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A centred Darboux chart and coordinate C¹ convergence supply smooth labelled end caps
with vanishing area, including the exact centre and attaching-side formulas. -/
theorem stripChartCaps_of_c1
    {l : Filter ℝ} {ε : ℝ → ℝ} {x : M}
    {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : x ∈ ψ.source) (hzero : ψ x = 0)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I ∞ u S)
    {L₀ L₁ : Set M} {Q₀ Q₁ : Submodule ℝ V}
    (hL₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hL₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    (hb₀ : ∀ s, u (s, 0) ∈ L₀) (hb₁ : ∀ s, u (s, 1) ∈ L₁)
    (hlim : Tendsto ε l (𝓝 0))
    (hcoord : ∀ᶠ s in l, ∀ t ∈ T, u (s, t) ∈ ψ.source ∧
      ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ ε s) :
    (∀ᶠ s in l, ContMDiff P I ∞ (stripChartCap ψ u s) ∧
      (∀ r, stripChartCap ψ u s (r, 0) ∈ L₀) ∧
      (∀ r, stripChartCap ψ u s (r, 1) ∈ L₁) ∧
      (∀ t, stripChartCap ψ u s (0, t) = x) ∧
      (∀ t, stripChartCap ψ u s (1, t) = u (s, Real.smoothTransition t)) ∧
      ∀ r, 1 ≤ r → ∀ t,
        stripChartCap ψ u s (r, t) = u (s, Real.smoothTransition t)) ∧
    Tendsto (fun s ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψ u s) z) l (𝓝 0) := by
  have hcentre : (0 : V) ∈ ψ.target := by simpa only [hzero] using ψ.map_source hx
  have hsmooth := eventually_stripChartCap_smooth_boundary ψ hcentre hu hL₀ hL₁ hb₀ hb₁
    hlim (a := id) (hcoord.mono fun s hs t ht ↦
      ⟨(hs t ht).1, (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht).2⟩)
  refine ⟨?_, ?_⟩
  · filter_upwards [hsmooth, hcoord] with s hs hc
    exact ⟨hs.1, hs.2.1, hs.2.2.1, stripChartCap_zero ψ hx hzero u s, hs.2.2.2,
      fun r hr t ↦ stripChartCap_of_one_le ψ (fun t ht ↦ (hc t ht).1) hr t⟩
  · exact tendsto_integral_stripChartCap_zero_of_c1 ψ hcentre hform
      (hu.of_le (by simp)) hlim (a := id) hcoord

end Chart

section Compact

variable {E F₀ F₁ H H₀ H₁ M N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- Every smooth finite-energy strip with compatible almost complex structure and transverse
compact Lagrangian boundary has smooth caps at both ends with vanishing symplectic area.
The caps are maps of the entire plane; the attaching side is the same endpoint-flattened
slice on both ends. -/
theorem exists_stripEndCaps_of_finiteEnergy
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic)
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁)
    (htrans : ∀ p q, i₀ p = i₁ q →
      IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
        (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I ∞ u S)
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hb₀ : ∀ s, u (s, 0) ∈ range i₀) (hb₁ : ∀ s, u (s, 1) ∈ range i₁)
    (hfin : stripMetricEnergy form J u ≠ ⊤) :
    ∃ xm ∈ range i₀ ∩ range i₁, ∃ xp ∈ range i₀ ∩ range i₁,
      ∃ cm cp : ℝ → ℝ × ℝ → M,
        (∀ᶠ s in atBot, ContMDiff P I ∞ (cm s) ∧
          (∀ r, cm s (r, 0) ∈ range i₀) ∧ (∀ r, cm s (r, 1) ∈ range i₁) ∧
          (∀ t, cm s (0, t) = xm) ∧
          (∀ t, cm s (1, t) = u (s, Real.smoothTransition t)) ∧
          ∀ r, 1 ≤ r → ∀ t, cm s (r, t) = u (s, Real.smoothTransition t)) ∧
        (∀ᶠ s in atTop, ContMDiff P I ∞ (cp s) ∧
          (∀ r, cp s (r, 0) ∈ range i₀) ∧ (∀ r, cp s (r, 1) ∈ range i₁) ∧
          (∀ t, cp s (0, t) = xp) ∧
          (∀ t, cp s (1, t) = u (s, Real.smoothTransition t)) ∧
          ∀ r, 1 ≤ r → ∀ t, cp s (r, t) = u (s, Real.smoothTransition t)) ∧
        Tendsto (fun s ↦ ∫ z in unitSquare, planeAreaDensity form.val (cm s) z)
          atBot (𝓝 0) ∧
        Tendsto (fun s ↦ ∫ z in unitSquare, planeAreaDensity form.val (cp s) z)
          atTop (𝓝 0) := by
  have hu₃ : ContMDiffOn P I 3 u S := hu.of_le (by simp)
  obtain ⟨xm, hxm, xp, hxp, hm, hp⟩ :=
    exists_strip_tendstoUniformlyOn_ends_of_finiteEnergy hJ.tames hL₀ hL₁ htrans
      hu₃ hph hb₀ hb₁ hfin
  obtain ⟨pm, hpm⟩ := hxm.1
  obtain ⟨qm, hqm⟩ := hxm.2
  obtain ⟨pp, hpp⟩ := hxp.1
  obtain ⟨qp, hqp⟩ := hxp.2
  have hm' : Tendsto u (atBot ×ˢ 𝓟 T) (𝓝 (i₁ qm)) := by
    rw [hqm]
    exact tendsto_prod_principal_iff.mpr hm
  have hp' : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 (i₀ pp)) := by
    rw [hpp]
    exact tendsto_prod_principal_iff.mpr hp
  obtain ⟨ψm, Qm, hxmψ, hψm₀, hm₀, hm₁, _, hformm, _, γm, hγm, _, hdecaym⟩ :=
    exists_stripEndC1_le_exp_atBot hω hJ hL₀ hL₁ (hpm.trans hqm.symm)
      (htrans pm qm (hpm.trans hqm.symm)) hu₃ hph hb₀ hb₁ hm' hfin
  obtain ⟨ψp, Qp, hxpψ, hψp₀, hp₀, hp₁, _, hformp, _, γp, hγp, _, hdecayp⟩ :=
    exists_stripEndC1_le_exp_atTop hω hJ hL₀ hL₁ (hpp.trans hqp.symm)
      (htrans pp qp (hpp.trans hqp.symm)) hu₃ hph hb₀ hb₁ hp' hfin
  obtain ⟨Cm, _, hCm⟩ := hdecaym (γm / 2) (half_pos hγm) (by linarith)
  obtain ⟨Cp, _, hCp⟩ := hdecayp (γp / 2) (half_pos hγp) (by linarith)
  have hεm : Tendsto (fun s : ℝ ↦ Cm * Real.exp (γm / 2 * s)) atBot (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (half_pos hγm))).const_mul Cm
  have hεp : Tendsto (fun s : ℝ ↦ Cp * Real.exp (-(γp / 2) * s)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hγp)))).const_mul Cp
  obtain ⟨hcapm, hlimm⟩ :=
    stripChartCaps_of_c1 ψm hxmψ hψm₀ hformm hu hm₀ hm₁ hb₀ hb₁ hεm hCm
  obtain ⟨hcapp, hlimp⟩ :=
    stripChartCaps_of_c1 ψp hxpψ hψp₀ hformp hu hp₀ hp₁ hb₀ hb₁ hεp hCp
  refine ⟨xm, hxm, xp, hxp, stripChartCap ψm u, stripChartCap ψp u, ?_, ?_, hlimm, hlimp⟩
  · simpa only [hqm] using hcapm
  · simpa only [hpp] using hcapp

end Compact

end JainFirst
