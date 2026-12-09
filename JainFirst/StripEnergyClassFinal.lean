module

public import JainFirst.StripCapsExhaustion
public import JainFirst.StripEnergyClassFinalHomotopy
public import JainFirst.StripEnergyClassFinalArea
import all JainFirst.StripCapsSquare

/-!
# Energy of a finite-energy strip is the area of its relative class

For a smooth finite-energy pseudoholomorphic strip with compatible almost complex structure in a
compact symplectic manifold, with boundary on two compact transversally intersecting
Lagrangians, the normalized energy equals the symplectic area of the relative class of its
compactification.

The proof combines the smooth chart caps at both ends of the strip, the labelled homotopy of the
capped squares to the compactified strip (`labelledHomotopic_stripCapsJoin_compactStripSquare`),
and the exact area formula for capped squares (`integral_planeAreaDensity_stripCapsJoin`), and
applies `stripMetricEnergy_toReal_eq_areaEvaluation_compactStripClass`.
-/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

section Lagrangian

variable {E F H H' M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- A Lagrangian embedding pulls a nondegenerate two-form back to zero. -/
theorem mpullback_eq_zero_of_isLagrangianEmbedding' {form : SmoothTwoForm I M}
    (hω : form.IsNondegenerate) {i : N → M} (hL : hω.IsLagrangianEmbedding I' i) :
    mpullback I' I i form.1 = 0 := by
  have hiso := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
    hL.isLagrangianMap.isIsotropicMap
  funext n
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply]
  have hv : (fun j ↦ mfderiv I' I i n (v j)) =
      ![mfderiv I' I i n (v 0), mfderiv I' I i n (v 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  have h := hiso n (v 0) (v 1)
  rw [SmoothBundleForm.eval₂_apply] at h
  exact h

end Lagrangian

variable {E F H H' M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Fin 2 → Set M} [∀ j, ChartedSpace H' (L j)]
  [∀ j, IsManifold I' ∞ (L j)] [∀ j, CompactSpace (L j)]

/-- **Energy equals the area of the relative class.** Let `u` be a smooth finite-energy
pseudoholomorphic strip for a compatible almost complex structure on a compact symplectic
manifold, with boundary on two compact embedded Lagrangians intersecting transversally. Let `v`
be the continuous compactification of `u` to `EReal × [0, 1]`, constant at the two ends. Then
the normalized energy of `u` is the symplectic area of the relative class `[u]` of `v`. -/
theorem stripMetricEnergy_toReal_eq_areaEvaluation_of_finiteEnergy
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic)
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    (hL : ∀ j, hω.isNondegenerate.IsLagrangianEmbedding I' (Subtype.val : L j → M))
    (htrans : ∀ (p : L 0) (q : L 1), (p : M) = q →
      IsCompl (LinearMap.range (mfderiv I' I (Subtype.val : L 0 → M) p).toLinearMap)
        (LinearMap.range (mfderiv I' I (Subtype.val : L 1 → M) q).toLinearMap))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I ∞ u S)
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hb₀ : ∀ s, u (s, 0) ∈ L 0) (hb₁ : ∀ s, u (s, 1) ∈ L 1)
    (hfin : stripMetricEnergy form J u ≠ ⊤)
    {xm xp : M} (v : C(EReal × T, M)) (hvu : ∀ (s : ℝ) t, v (s, t) = u (s, t))
    (hvm : ∀ t, v (⊥, t) = xm) (hvp : ∀ t, v (⊤, t) = xp)
    (hv₀ : ∀ e, v (e, 0) ∈ L 0) (hv₁ : ∀ e, v (e, 1) ∈ L 1) :
    (stripMetricEnergy form J u).toReal =
      PolygonClass.areaEvaluation L form ((SmoothForm.isClosed_def form).mp hω.isClosed)
        (fun j ↦ (hL j).isSmoothEmbedding.contMDiff)
        (fun j ↦ mpullback_eq_zero_of_isLagrangianEmbedding' hω.isNondegenerate (hL j))
        (compactStripClass v hvm hvp hv₀ hv₁) := by
  have hb₀' : ∀ s, u (s, 0) ∈ range (Subtype.val : L 0 → M) :=
    fun s ↦ ⟨⟨u (s, 0), hb₀ s⟩, rfl⟩
  have hb₁' : ∀ s, u (s, 1) ∈ range (Subtype.val : L 1 → M) :=
    fun s ↦ ⟨⟨u (s, 1), hb₁ s⟩, rfl⟩
  have hu₃ : ContMDiffOn P I 3 u S := hu.of_le (by simp)
  obtain ⟨xm', hxm', xp', hxp', hm, hp⟩ :=
    exists_strip_tendstoUniformlyOn_ends_of_finiteEnergy hJ.tames (hL 0) (hL 1) htrans
      hu₃ hph hb₀' hb₁' hfin
  -- the limits of the strip are the end values of the compactification
  have hslice (e : EReal) (l : Filter ℝ) (he : Tendsto Real.toEReal l (𝓝 e)) :
      Tendsto (fun s : ℝ ↦ u (s, 0)) l (𝓝 (v (e, 0))) := by
    have h := (v.continuous.tendsto (e, 0)).comp (he.prodMk_nhds tendsto_const_nhds)
    refine h.congr fun s ↦ ?_
    simp only [Function.comp_apply, hvu, Set.Icc.coe_zero]
  have hxm : xm' = xm := tendsto_nhds_unique (hm.tendsto_at ⟨le_rfl, zero_le_one⟩)
    (by simpa only [hvm] using hslice ⊥ atBot EReal.tendsto_coe_atBot)
  have hxp : xp' = xp := tendsto_nhds_unique (hp.tendsto_at ⟨le_rfl, zero_le_one⟩)
    (by simpa only [hvp] using hslice ⊤ atTop EReal.tendsto_coe_atTop)
  subst hxm hxp
  -- simultaneous Darboux charts and exponential decay at both ends
  obtain ⟨pm, hpm⟩ := hxm'.1
  obtain ⟨qm, hqm⟩ := hxm'.2
  obtain ⟨pp, hpp⟩ := hxp'.1
  obtain ⟨qp, hqp⟩ := hxp'.2
  have hm' : Tendsto u (atBot ×ˢ 𝓟 T) (𝓝 ((Subtype.val : L 1 → M) qm)) := by
    rw [hqm]
    exact tendsto_prod_principal_iff.mpr hm
  have hp' : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 ((Subtype.val : L 0 → M) pp)) := by
    rw [hpp]
    exact tendsto_prod_principal_iff.mpr hp
  obtain ⟨ψm, Qm, hxmψ, hψm₀, hm₀, hm₁, _, hformm, _, γm, hγm, _, hdecaym⟩ :=
    exists_stripEndC1_le_exp_atBot hω hJ (hL 0) (hL 1) (hpm.trans hqm.symm)
      (htrans pm qm (hpm.trans hqm.symm)) hu₃ hph hb₀' hb₁' hm' hfin
  obtain ⟨ψp, Qp, hxpψ, hψp₀, hp₀, hp₁, _, hformp, _, γp, hγp, _, hdecayp⟩ :=
    exists_stripEndC1_le_exp_atTop hω hJ (hL 0) (hL 1) (hpp.trans hqp.symm)
      (htrans pp qp (hpp.trans hqp.symm)) hu₃ hph hb₀' hb₁' hp' hfin
  rw [hqm] at hxmψ hψm₀
  rw [hpp] at hxpψ hψp₀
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
    stripChartCaps_of_c1 ψm hxmψ hψm₀ hformm hu hm₀ hm₁ hb₀' hb₁' hεm hCm
  obtain ⟨hcapp, hlimp⟩ :=
    stripChartCaps_of_c1 ψp hxpψ hψp₀ hformp hu hp₀ hp₁ hb₀' hb₁' hεp hCp
  rw [Subtype.range_coe] at hm₀ hm₁ hp₀ hp₁
  -- fixed balls in the two charts containing all distant slices
  obtain ⟨rm, hrm, hballm⟩ := Metric.mem_nhds_iff.mp (ψm.open_target.mem_nhds
    (by simpa only [hψm₀] using ψm.map_source hxmψ))
  obtain ⟨rp, hrp, hballp⟩ := Metric.mem_nhds_iff.mp (ψp.open_target.mem_nhds
    (by simpa only [hψp₀] using ψp.map_source hxpψ))
  have hsmallm : ∀ᶠ s in atBot, ∀ t ∈ T, u (s, t) ∈ ψm.source ∧ ‖ψm (u (s, t))‖ < rm := by
    filter_upwards [hCm, hεm.eventually (gt_mem_nhds hrm)] with s hs hsr t ht
    exact ⟨(hs t ht).1,
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht).2).trans_lt hsr⟩
  have hsmallp : ∀ᶠ s in atTop, ∀ t ∈ T, u (s, t) ∈ ψp.source ∧ ‖ψp (u (s, t))‖ < rp := by
    filter_upwards [hCp, hεp.eventually (gt_mem_nhds hrp)] with s hs hsr t ht
    exact ⟨(hs t ht).1,
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht).2).trans_lt hsr⟩
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hcapm.and hsmallm)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hcapp.and hsmallp)
  -- exhausting cutoffs
  let a : ℕ → ℝ := fun n ↦ min A 0 - n - 1
  let b : ℕ → ℝ := fun n ↦ max B 0 + n + 1
  have haA (n : ℕ) : a n ≤ A := by
    dsimp [a]
    linarith [min_le_left A 0, Nat.cast_nonneg (α := ℝ) n]
  have hbB (n : ℕ) : B ≤ b n := by
    dsimp [b]
    linarith [le_max_left B 0, Nat.cast_nonneg (α := ℝ) n]
  have hab (n : ℕ) : a n < b n := by
    dsimp [a, b]
    linarith [min_le_right A 0, le_max_right B 0, Nat.cast_nonneg (α := ℝ) n]
  have ha : Tendsto a atTop atBot := by
    refine tendsto_atBot.mpr fun r ↦ ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (min A 0 - r))] with n hn
    dsimp [a]
    linarith
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun r ↦ ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (r - max B 0))] with n hn
    dsimp [b]
    linarith
  have hmem {j : Fin 2} {y : M} (hy : y ∈ range (Subtype.val : L j → M)) : y ∈ L j := by
    rwa [Subtype.range_coe] at hy
  -- the smooth capped squares
  let W : ℕ → SmoothLabelledSquare I I' L _ _ := fun n ↦
    smoothLabelledSquare_of_stripCaps (fun j ↦ (hL j).isSmoothEmbedding)
      hu (hA _ (haA n)).1.1 (hB _ (hbB n)).1.1 hb₀ hb₁
      (hA _ (haA n)).1.2.2.2.1 (hB _ (hbB n)).1.2.2.2.1
      (hA _ (haA n)).1.2.2.2.2.2 (hB _ (hbB n)).1.2.2.2.2.2
      (fun r ↦ hmem ((hA _ (haA n)).1.2.1 r))
      (fun r ↦ hmem ((hA _ (haA n)).1.2.2.1 r))
      (fun r ↦ hmem ((hB _ (hbB n)).1.2.1 r))
      (fun r ↦ hmem ((hB _ (hbB n)).1.2.2.1 r))
  have hWmap (n : ℕ) : (W n).map =
      stripCapsJoin u (stripChartCap ψm u (a n)) (stripChartCap ψp u (b n)) (a n) (b n) := rfl
  -- each capped square represents the compactified strip
  have hW (n : ℕ) := labelledHomotopic_stripCapsJoin_compactStripSquare ψm ψp hrm hrp hxmψ
    hψm₀ hxpψ hψp₀ hballm hballp hm₀ hm₁ hp₀ hp₁
    (fun s hs ↦ (hA s (hs.trans (haA n))).2) (fun s hs ↦ (hB s ((hbB n).trans hs)).2)
    v hvu hvm hvp hv₀ hv₁ (W n) (hWmap n)
  -- the cap contributions vanish
  have hcap : Tendsto (fun n ↦ (∫ z in unitSquare, planeAreaDensity form.val (W n).map z) -
      ∫ z in Icc (a n) (b n) ×ˢ T, stripSymplecticAreaDensity form u z) atTop (𝓝 0) := by
    have h := (hlimm.comp ha).sub (hlimp.comp hb)
    rw [sub_self] at h
    refine h.congr fun n ↦ ?_
    rw [hWmap n, integral_planeAreaDensity_stripCapsJoin (hab n) hu
      (hA _ (haA n)).1.1 (hB _ (hbB n)).1.1 (hA _ (haA n)).1.2.2.2.2.2
      (hB _ (hbB n)).1.2.2.2.2.2]
    simp only [Function.comp_apply]
    ring
  exact stripMetricEnergy_toReal_eq_areaEvaluation_compactStripClass _ _ _ hJ.tames
    (hu.of_le (by simp)) (fun z hz ↦ hph.isPseudoholomorphicWithinAt hz) hfin v hvm hvp hv₀ hv₁
    W hW ha hb hcap

/-- **Energy equals the area of the relative class**, with the compactification constructed.
Every smooth finite-energy pseudoholomorphic strip as in
`stripMetricEnergy_toReal_eq_areaEvaluation_of_finiteEnergy` has a continuous
compactification `v` to `EReal × [0, 1]`, constant at two intersection points of the labels, and
its normalized energy is the symplectic area of the relative class of `v`. -/
theorem exists_compactStripClass_stripMetricEnergy_eq
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic)
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    (hL : ∀ j, hω.isNondegenerate.IsLagrangianEmbedding I' (Subtype.val : L j → M))
    (htrans : ∀ (p : L 0) (q : L 1), (p : M) = q →
      IsCompl (LinearMap.range (mfderiv I' I (Subtype.val : L 0 → M) p).toLinearMap)
        (LinearMap.range (mfderiv I' I (Subtype.val : L 1 → M) q).toLinearMap))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I ∞ u S)
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hb₀ : ∀ s, u (s, 0) ∈ L 0) (hb₁ : ∀ s, u (s, 1) ∈ L 1)
    (hfin : stripMetricEnergy form J u ≠ ⊤) :
    ∃ (xm xp : M) (v : C(EReal × T, M)) (hvm : ∀ t, v (⊥, t) = xm)
      (hvp : ∀ t, v (⊤, t) = xp) (hv₀ : ∀ e, v (e, 0) ∈ L 0) (hv₁ : ∀ e, v (e, 1) ∈ L 1),
      xm ∈ L 0 ∩ L 1 ∧ xp ∈ L 0 ∩ L 1 ∧ (∀ (s : ℝ) t, v (s, t) = u (s, t)) ∧
      (stripMetricEnergy form J u).toReal =
        PolygonClass.areaEvaluation L form ((SmoothForm.isClosed_def form).mp hω.isClosed)
          (fun j ↦ (hL j).isSmoothEmbedding.contMDiff)
          (fun j ↦ mpullback_eq_zero_of_isLagrangianEmbedding' hω.isNondegenerate (hL j))
          (compactStripClass v hvm hvp hv₀ hv₁) := by
  have hb₀' : ∀ s, u (s, 0) ∈ range (Subtype.val : L 0 → M) :=
    fun s ↦ ⟨⟨u (s, 0), hb₀ s⟩, rfl⟩
  have hb₁' : ∀ s, u (s, 1) ∈ range (Subtype.val : L 1 → M) :=
    fun s ↦ ⟨⟨u (s, 1), hb₁ s⟩, rfl⟩
  obtain ⟨xm, hxm, xp, hxp, hm, hp⟩ :=
    exists_strip_tendstoUniformlyOn_ends_of_finiteEnergy hJ.tames (hL 0) (hL 1) htrans
      (hu.of_le (by simp)) hph hb₀' hb₁' hfin
  rw [Subtype.range_coe, Subtype.range_coe] at hxm hxp
  obtain ⟨v, hvu, hvm, hvp⟩ := exists_continuous_stripCompactification hu.continuousOn hm hp
  have hv₀ (e : EReal) : v (e, 0) ∈ L 0 := by
    induction e using EReal.rec with
    | bot => rw [hvm]; exact hxm.1
    | top => rw [hvp]; exact hxp.1
    | coe s => rw [hvu]; exact hb₀ s
  have hv₁ (e : EReal) : v (e, 1) ∈ L 1 := by
    induction e using EReal.rec with
    | bot => rw [hvm]; exact hxm.2
    | top => rw [hvp]; exact hxp.2
    | coe s => rw [hvu]; exact hb₁ s
  exact ⟨xm, xp, v, hvm, hvp, hv₀, hv₁, hxm, hxp, hvu,
    stripMetricEnergy_toReal_eq_areaEvaluation_of_finiteEnergy hω hJ hL htrans hu hph hb₀ hb₁
      hfin v hvu hvm hvp hv₀ hv₁⟩

end JainFirst
