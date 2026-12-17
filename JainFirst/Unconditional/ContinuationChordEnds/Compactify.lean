module

public import JainFirst.StripEndConvergence
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Compactified squares with non-constant end chords, and localized squares

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

The published compactification `JainFirst.exists_continuous_stripCompactification`
(StripEndConvergence.lean) has constant end values (straightened strips). A continuation level has two
end chords which are not constant in time, so the compactification is re-proved here for uniform limits
`t ↦ x(t)` at both ends (`exists_square_of_chords`).

A raw closed-strip map `v` has no ends before its chords are known. Every published estimate for
compactified squares is applied to `localSquare v c`, a square whose strip map is `v` on the unit window
`|s - c| ≤ 1` and is frozen at the slice `s = c` far from it (`stripMap_localSquare_of_near`).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer

set_option autoImplicit false

/-- A point of the chord interval is fixed by the clamping parameter. -/
theorem chordParameter_coe (t : ChordInterval) : chordParameter (t : ℝ) = t :=
  projIcc_val zero_le_one t

/-- Uniform limits at both ends which are arbitrary continuous paths give a continuous
compactification of the strip on `EReal × [0, 1]`. -/
theorem exists_continuous_stripCompactification_of_chords {M : Type} [MetricSpace M]
    {u : ℝ × ℝ → M} (hu : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) 1))
    {xMinus xPlus : C(ChordInterval, M)}
    (hMinus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun t ↦ xMinus (chordParameter t))
      atBot (Icc (0 : ℝ) 1))
    (hPlus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun t ↦ xPlus (chordParameter t))
      atTop (Icc (0 : ℝ) 1)) :
    ∃ w : C(EReal × ChordInterval, M),
      (∀ s : ℝ, ∀ t : ChordInterval, w ((s : EReal), t) = u (s, t)) ∧
        (∀ t, w (⊥, t) = xMinus t) ∧ (∀ t, w (⊤, t) = xPlus t) := by
  classical
  let D := EReal × ChordInterval
  let w (z : D) : M :=
    if z.1 = ⊥ then xMinus z.2 else if z.1 = ⊤ then xPlus z.2 else u (z.1.toReal, z.2)
  have hD : Continuous w := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    change Tendsto w (𝓝 z) (𝓝 (w z))
    by_cases ht : z.1 = ⊤
    · rw [show w z = xPlus z.2 by simp [w, ht]]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨s, hs⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hPlus (ε / 2) (half_pos hε))
      have hsz : (s : EReal) < z.1 := by simpa only [ht] using EReal.coe_lt_top s
      have hnear : ∀ᶠ y : D in 𝓝 z, (s : EReal) < y.1 :=
        (continuous_fst.tendsto z).eventually (lt_mem_nhds hsz)
      have hpath : ∀ᶠ y : D in 𝓝 z, dist (xPlus y.2) (xPlus z.2) < ε / 2 :=
        (continuous_snd.tendsto z).eventually
          ((xPlus.continuous.tendsto z.2).eventually (ball_mem_nhds _ (half_pos hε)))
      filter_upwards [hnear, hpath] with y hy hyp
      have hbot : y.1 ≠ ⊥ := ne_bot_of_gt hy
      by_cases hytop : y.1 = ⊤
      · simpa [w, hytop] using hyp.trans (half_lt_self hε)
      have hsy : s ≤ y.1.toReal := by
        rw [← EReal.coe_toReal hytop hbot] at hy
        exact (EReal.coe_lt_coe_iff.mp hy).le
      rw [show w y = u (y.1.toReal, y.2) by simp [w, hbot, hytop]]
      have h1 := hs y.1.toReal hsy y.2 y.2.property
      rw [chordParameter_coe] at h1
      calc dist (u (y.1.toReal, y.2)) (xPlus z.2)
          ≤ dist (u (y.1.toReal, y.2)) (xPlus y.2) + dist (xPlus y.2) (xPlus z.2) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 hyp
        _ = ε := add_halves ε
    by_cases hb : z.1 = ⊥
    · rw [show w z = xMinus z.2 by simp [w, hb]]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨s, hs⟩ := eventually_atBot.mp
        (Metric.tendstoUniformlyOn_iff.mp hMinus (ε / 2) (half_pos hε))
      have hzs : z.1 < (s : EReal) := by simpa only [hb] using EReal.bot_lt_coe s
      have hnear : ∀ᶠ y : D in 𝓝 z, y.1 < (s : EReal) :=
        (continuous_fst.tendsto z).eventually (gt_mem_nhds hzs)
      have hpath : ∀ᶠ y : D in 𝓝 z, dist (xMinus y.2) (xMinus z.2) < ε / 2 :=
        (continuous_snd.tendsto z).eventually
          ((xMinus.continuous.tendsto z.2).eventually (ball_mem_nhds _ (half_pos hε)))
      filter_upwards [hnear, hpath] with y hy hyp
      by_cases hbot : y.1 = ⊥
      · simpa [w, hbot] using hyp.trans (half_lt_self hε)
      have hytop : y.1 ≠ ⊤ := ne_top_of_lt hy
      have hsy : y.1.toReal ≤ s := by
        rw [← EReal.coe_toReal hytop hbot] at hy
        exact (EReal.coe_lt_coe_iff.mp hy).le
      rw [show w y = u (y.1.toReal, y.2) by simp [w, hbot, hytop]]
      have h1 := hs y.1.toReal hsy y.2 y.2.property
      rw [chordParameter_coe] at h1
      calc dist (u (y.1.toReal, y.2)) (xMinus z.2)
          ≤ dist (u (y.1.toReal, y.2)) (xMinus y.2) + dist (xMinus y.2) (xMinus z.2) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 hyp
        _ = ε := add_halves ε
    let f : D → ℝ × ℝ := fun y ↦ (y.1.toReal, y.2)
    have hf : ContinuousAt f z := by
      change Tendsto f (𝓝 z) (𝓝 (z.1.toReal, (z.2 : ℝ)))
      have htarget : 𝓝 (z.1.toReal, (z.2 : ℝ)) = 𝓝 z.1.toReal ×ˢ 𝓝 (z.2 : ℝ) := nhds_prod_eq
      rw [htarget]
      exact ((EReal.tendsto_toReal ht hb).comp continuous_fst.continuousAt).prodMk
        ((continuous_subtype_val.comp continuous_snd).continuousAt)
    have hf' : Tendsto f (𝓝 z) (𝓝[univ ×ˢ Icc (0 : ℝ) 1] f z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf, Eventually.of_forall
        (fun y ↦ ⟨mem_univ _, y.2.property⟩)⟩
    have hne (e : EReal) (he : z.1 ≠ e) : ∀ᶠ y : D in 𝓝 z, y.1 ≠ e :=
      (continuous_fst.tendsto z).eventually (compl_singleton_mem_nhds_iff.mpr he)
    have hv : (u ∘ f) =ᶠ[𝓝 z] w := by
      filter_upwards [hne ⊥ hb, hne ⊤ ht] with y hyMinus hyPlus
      simp [w, f, hyMinus, hyPlus]
    rw [show w z = u (f z) by simp [w, f, hb, ht]]
    exact ((hu (f z) ⟨mem_univ _, z.2.property⟩).tendsto.comp hf').congr' hv
  refine ⟨⟨w, hD⟩, ?_, ?_, ?_⟩
  · intro s t
    simp [w]
  · intro t
    simp [w]
  · intro t
    simp [w]

/-- The native compactified square with two arbitrary end chords. Its strip map is the given map on the
closed strip, and its two vertical sides are the two given paths. -/
theorem exists_square_of_chords {M : Type} [MetricSpace M]
    {u : ℝ × ℝ → M} (hu : ContinuousOn u closedStrip)
    {xMinus xPlus : C(ChordInterval, M)}
    (hMinus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun t ↦ xMinus (chordParameter t))
      atBot (Icc (0 : ℝ) 1))
    (hPlus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun t ↦ xPlus (chordParameter t))
      atTop (Icc (0 : ℝ) 1)) :
    ∃ W : C(ChordInterval × ChordInterval, M),
      (∀ z ∈ closedStrip, stripMap W z = u z) ∧
        (∀ t, W (chordStart, t) = xMinus t) ∧ (∀ t, W (chordFinish, t) = xPlus t) := by
  have hu' : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) 1) :=
    hu.mono (fun z hz ↦ hz.2)
  obtain ⟨F, hF, hFbot, hFtop⟩ :=
    exists_continuous_stripCompactification_of_chords hu' hMinus hPlus
  let H : C(ChordInterval, EReal) := ⟨NativeInterface.V2.stripEndHomeomorph.symm,
    NativeInterface.V2.stripEndHomeomorph.symm.continuous⟩
  have hH (s : ℝ) : H (stripParameter s) = (s : EReal) :=
    NativeInterface.V2.stripEndHomeomorph.symm_apply_eq.mpr
      (NativeInterface.V2.stripEndHomeomorph_coe s).symm
  have hHbot : H chordStart = ⊥ := NativeInterface.V2.stripEndHomeomorph.symm_apply_eq.mpr
    NativeInterface.V2.stripEndHomeomorph_bot.symm
  have hHtop : H chordFinish = ⊤ := NativeInterface.V2.stripEndHomeomorph.symm_apply_eq.mpr
    NativeInterface.V2.stripEndHomeomorph_top.symm
  refine ⟨F.comp (H.prodMap (ContinuousMap.id _)), ?_, ?_, ?_⟩
  · intro z hz
    change F (H (stripParameter z.1), chordParameter z.2) = u z
    rw [hH, hF]
    have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    rw [ht]
  · intro t
    change F (H chordStart, t) = xMinus t
    rw [hHbot, hFbot]
  · intro t
    change F (H chordFinish, t) = xPlus t
    rw [hHtop, hFtop]

/-! ## Localized squares -/

/-- The smooth freezing reparametrization around `c`: the identity on `[c - 1, c + 1]` and the
constant `c` outside `(c - 2, c + 2)`. -/
def freezeParameter (c : ℝ) (s : ℝ) : ℝ :=
  c + (s - c) * (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump c) s

theorem contDiff_freezeParameter (c : ℝ) : ContDiff ℝ ∞ (freezeParameter c) := by
  unfold freezeParameter
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump c).contDiff)

theorem freezeParameter_of_near {c s : ℝ} (hs : |s - c| ≤ 1) : freezeParameter c s = s := by
  unfold freezeParameter
  rw [ContDiffBump.one_of_mem_closedBall _ (by rw [mem_closedBall, Real.dist_eq]; exact hs)]
  ring

theorem freezeParameter_of_far {c s : ℝ} (hs : 2 ≤ |s - c|) : freezeParameter c s = c := by
  unfold freezeParameter
  rw [ContDiffBump.zero_of_le_dist _ (by rw [Real.dist_eq]; exact hs)]
  ring

/-- The localized raw map: the given map read through the freezing reparametrization. -/
def localRaw {M : Type} (v : ℝ × ℝ → M) (c : ℝ) (z : ℝ × ℝ) : M :=
  v (freezeParameter c z.1, z.2)

/-- The frozen slice path `t ↦ v (c, t)` on the chord interval. -/
def frozenSlice {M : Type} [TopologicalSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) (c : ℝ) : C(ChordInterval, M) :=
  ⟨fun t ↦ v (c, t), hv.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    (fun t ↦ t.property)⟩

private theorem localRaw_tendsto {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) (c : ℝ) (l : Filter ℝ)
    (hl : ∀ᶠ s in l, 2 ≤ |s - c|) :
    TendstoUniformlyOn (fun s t ↦ localRaw v c (s, t))
      (fun t ↦ frozenSlice hv c (chordParameter t)) l (Icc (0 : ℝ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hl] with s hs t ht
  have h1 : localRaw v c (s, t) = v (c, t) := by
    simp only [localRaw, freezeParameter_of_far hs]
  have h2 : frozenSlice hv c (chordParameter t) = v (c, t) := by
    simp only [frozenSlice, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one ht]
  rw [h1, h2, dist_self]
  exact hε

/-- The localized square of a closed-strip map around the slice `c`. -/
theorem exists_localSquare {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) (c : ℝ) :
    ∃ W : C(ChordInterval × ChordInterval, M), ∀ z ∈ closedStrip, stripMap W z = localRaw v c z := by
  have hu : ContinuousOn (localRaw v c) closedStrip := by
    refine hv.comp ?_ (fun z hz ↦ hz)
    exact (((contDiff_freezeParameter c).continuous.comp continuous_fst).prodMk
      continuous_snd).continuousOn
  have hbot : ∀ᶠ s in atBot, 2 ≤ |s - c| := by
    filter_upwards [eventually_le_atBot (c - 2)] with s hs
    rw [abs_of_nonpos (by linarith)]
    linarith
  have htop : ∀ᶠ s in atTop, 2 ≤ |s - c| := by
    filter_upwards [eventually_ge_atTop (c + 2)] with s hs
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨W, hW, -, -⟩ := exists_square_of_chords hu (localRaw_tendsto hv c atBot hbot)
    (localRaw_tendsto hv c atTop htop)
  exact ⟨W, hW⟩

/-- The chosen localized square around the slice `c`. -/
def localSquare {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) (c : ℝ) : C(ChordInterval × ChordInterval, M) :=
  (exists_localSquare hv c).choose

theorem stripMap_localSquare {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) (c : ℝ) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    stripMap (localSquare hv c) z = localRaw v c z :=
  (exists_localSquare hv c).choose_spec z hz

/-- On the unit window around `c` the localized square reads the original map. -/
theorem stripMap_localSquare_of_near {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) {c : ℝ} {z : ℝ × ℝ} (hz : z ∈ closedStrip)
    (hc : |z.1 - c| ≤ 1) : stripMap (localSquare hv c) z = v z := by
  rw [stripMap_localSquare hv c hz, localRaw, freezeParameter_of_near hc]

/-- Every value of the localized square on the closed strip is a value of the original map on the
closed strip. -/
theorem stripMap_localSquare_mem_image {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) (c : ℝ) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    stripMap (localSquare hv c) z ∈ v '' closedStrip := by
  rw [stripMap_localSquare hv c hz]
  exact ⟨(freezeParameter c z.1, z.2), hz, rfl⟩

/-- The localized square is smooth on the closed strip when the original map is. -/
theorem localSquare_smooth {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ v closedStrip) (c : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap (localSquare hv.continuousOn c)) closedStrip := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (freezeParameter c z.1, z.2)) :=
    ((contDiff_freezeParameter c).comp contDiff_fst).prodMk contDiff_snd
  refine (hv.comp hg.contMDiff.contMDiffOn (fun z hz ↦ hz)).congr ?_
  intro z hz
  exact stripMap_localSquare hv.continuousOn c hz

/-- Near an interior point of the unit window the localized square and the original map agree. -/
theorem stripMap_localSquare_eventuallyEq {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) {c : ℝ} {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (hc : |z.1 - c| < 1) : stripMap (localSquare hv c) =ᶠ[𝓝 z] v := by
  have hopen : IsOpen (openStrip ∩ {y : ℝ × ℝ | |y.1 - c| < 1}) :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hz, hc⟩] with y hy
  exact stripMap_localSquare_of_near hv (Ioo_subset_Icc_self hy.1) hy.2.le

/-- Within the closed strip, near a point of the open unit window, the localized square and the
original map agree. -/
theorem stripMap_localSquare_eventuallyEq_within {M : Type} [MetricSpace M] {v : ℝ × ℝ → M}
    (hv : ContinuousOn v closedStrip) {c : ℝ} {z : ℝ × ℝ} (hc : |z.1 - c| < 1) :
    stripMap (localSquare hv c) =ᶠ[𝓝[closedStrip] z] v := by
  have hopen : IsOpen {y : ℝ × ℝ | |y.1 - c| < 1} :=
    isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const
  filter_upwards [inter_mem_nhdsWithin closedStrip (hopen.mem_nhds hc)] with y hy
  exact stripMap_localSquare_of_near hv hy.1 hy.2.le

end JainFirst.Unconditional.ContinuationChordEnds
