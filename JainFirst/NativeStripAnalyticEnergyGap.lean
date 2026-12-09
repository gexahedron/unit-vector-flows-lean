module

public import JainFirst.NativeStripBoundedCutEnergy
public import JainFirst.NativeStripChartGradient
public import JainFirst.NativeStripGlobalConfinement
public import JainFirst.NativeStripLocallySmallNeck
public import JainFirst.NativeStripLimitChords
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-!
# An analytic energy gap for actual native Hamiltonian strips

A sequence of nonstationary strips with shrinking energy has uniformly short
slices and bounded closed-strip gradients in the true moving frame. The output
chord isolates its entire image near that chord. Both limiting chords then
coincide. Exactness of its centered Darboux chart forces eventual zero energy.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "T" => Icc (0 : ℝ) 1

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} (P : StripData form)
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "L₀" => range j₀
local notation "L₁" => range j₁
local notation "L₁'" => chordFlow P 0 1 ⁻¹' range j₁

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] [TopologicalSpace H₀]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁] in
private theorem straightened_chart_values_shrink
    {A : StripData form} {X Y : Set M} {g h : HamiltonianChord A X Y}
    (hω : form.IsSymplectic) (u : Strip A g h)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (p : M) (hp : p ∈ ψ.source) (hCenter : ψ p = 0)
    (hg : g.val chordStart = p) (hh : h.val chordStart = p) :
    ∀ ε > (0 : ℝ), let w := ψ ∘ stripMap (chordFlowStraightenedStrip hω u).map
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, ‖w (s, t)‖ < ε) ∧
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, ‖w (s, t)‖ < ε) := by
  intro ε hε
  let v := chordFlowStraightenedStrip hω u
  have hψcont := ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hp)
  have hevent : ∀ᶠ x : M in 𝓝 p, ψ x ∈ ball 0 ε := by
    have hb : ball (0 : V) ε ∈ 𝓝 (ψ p) := hCenter.symm ▸ Metric.ball_mem_nhds 0 hε
    exact hψcont.tendsto.eventually hb
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.1 hevent
  let f := ContinuousMap.const ChordInterval p
  have hIn : Tendsto v.slice atTop (𝓝 f) := by
    have he : (chordFlowStraightenedChord hω g).val = f :=
      ContinuousMap.ext fun t ↦ (chordFlowStraightenedChord_apply hω g t).trans hg
    rw [← he]
    exact v.tendsto_slice_atInput
  have hOut : Tendsto v.slice atBot (𝓝 f) := by
    have he : (chordFlowStraightenedChord hω h).val = f :=
      ContinuousMap.ext fun t ↦ (chordFlowStraightenedChord_apply hω h t).trans hh
    rw [← he]
    exact v.tendsto_slice_atOutput
  have hValue (s : ℝ) (hs : dist (v.slice s) f < δ) (t : ℝ) (ht : t ∈ T) :
      ‖ψ (stripMap v.map (s, t))‖ < ε := by
    let t' : ChordInterval := ⟨t, ht⟩
    have htt : chordParameter t = t' := projIcc_of_mem zero_le_one ht
    have hEq : stripMap v.map (s, t) = v.slice s t' := by
      change v.map (stripParameter s, chordParameter t) = _
      rw [htt]
      rfl
    rw [hEq]
    exact mem_ball_zero_iff.1 (hnear
      ((ContinuousMap.dist_apply_le_dist t').trans_lt hs : dist (v.slice s t') (f t') < δ))
  exact ⟨(Metric.tendsto_nhds.1 hOut δ hδ).mono hValue,
    (Metric.tendsto_nhds.1 hIn δ hδ).mono hValue⟩

/-- A bounded-energy sequence whose physical local window masses vanish
uniformly across the whole strip is eventually stationary. -/
theorem eventually_hamiltonianStrip_stationary_of_all_windows_small
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hdisc : IsDiscrete (L₀ ∩ L₁'))
    {input output : HamiltonianChord P L₀ L₁} (u : ℕ → Strip P input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε) :
    ∀ᶠ n in atTop, ¬(u n).Nonstationary := by
  let D := chordFlowStraightenedData P hω
  let v (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let w (n : ℕ) := stripMap (v n).map
  have hEbound (n : ℕ) : (v n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n)
  have hMass' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ (univ : Set ℝ),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (v n).complexDensity z) < ε := by
    intro ε hε
    filter_upwards [hMass ε hε] with n hn s _
    change (∫ z in _, (chordFlowStraightenedStrip hω (u n)).complexDensity z) < ε
    rw [chordFlowStraightenedStrip_complexDensity]
    exact hn s
  have hj₁' := chordFlowReverse_lagrangianEmbedding P hω hnd.2.1 1
  have hL₁' : L₁' = range (chordFlow P 1 0 ∘ j₁) :=
    (chordFlowReverse_range P hω j₁).symm
  obtain ⟨hwidth, B, hgrad⟩ := nativeStrip_locallySmallNeck_controls he he' hω hnd.1
    hj₁' rfl hL₁' v (fun _ _ ↦ rfl) hEbound hMass'
  have hp : chordFlow P 0 1 (output.val chordStart) ∈ L₁ := by
    rw [chord_eq_flow P hω.isNondegenerate output chordFinish]
    exact output.property.2.1
  let p : ↥(L₀ ∩ L₁') := ⟨output.val chordStart, output.property.1, hp⟩
  let U (n : ℕ) : C(ℝ × ChordInterval, M) :=
    (⟨(v n).slice, (v n).continuous_slice⟩ : C(ℝ, C(ChordInterval, M))).uncurry
  have hValue (n : ℕ) (s : ℝ) (t : ChordInterval) :
      U n (s, t) = w n (s, t) := by
    change (v n).map (stripParameter s, t) = (v n).map (stripParameter s, chordParameter t)
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    rw [ht]
  have hTime (n : ℕ) (s : ℝ) (t : ChordInterval) :
      w n (s, t) = (v n).complexMap ((s : ℂ) + (t : ℝ) • Complex.I) := by
    rw [← equivRealProdCLM_symm_eq_stripPoint]
    change w n (s, t) = w n (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm (s, (t : ℝ))))
    rw [Complex.equivRealProdCLM.apply_symm_apply]
  have hOut (n : ℕ) : Tendsto (fun s : ℝ ↦ (U n).curry s) atBot
      (𝓝 (ContinuousMap.const ChordInterval (p : M))) := by
    have hc : (chordFlowStraightenedChord hω output).val = ContinuousMap.const ChordInterval (p : M) :=
      ContinuousMap.ext fun t ↦ chordFlowStraightenedChord_apply hω output t
    have hm : (fun s : ℝ ↦ (U n).curry s) = (v n).slice := by
      funext s
      exact ContinuousMap.ext fun _ ↦ rfl
    rw [hm, ← hc]
    exact (v n).tendsto_slice_atOutput
  have hCompact₀ : IsCompact L₀ := isCompact_range hnd.1.isEmbedding.continuous
  have hClosed₁ : IsClosed L₁' :=
    hL₁' ▸ (isCompact_range hj₁'.isEmbedding.continuous).isClosed
  have hNear := whole_strip_tendsto_of_slice_width_atOutput hCompact₀ hClosed₁ hdisc p U
    (fun n s ↦ ⟨(v n).atLower (stripParameter s), (v n).atUpper (stripParameter s)⟩)
    hOut (fun d hd ↦ by
      filter_upwards [hwidth d hd] with n hn s t
      rw [hValue n s t, hValue n s 0, hTime n s t, hTime n s 0]
      simpa using hn s (mem_univ _) (t : ℝ) t.property)
  have hSame : input.val chordStart = (p : M) := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨n, hn⟩ := (hNear ε hε).exists
    have hIn := (continuous_eval_const (0 : ChordInterval)).continuousAt.tendsto.comp
      (v n).tendsto_slice_atInput
    have hlim : Tendsto (fun s : ℝ ↦ U n (s, (0 : ChordInterval))) atTop
        (𝓝 (input.val chordStart)) := by
      change Tendsto (fun s ↦ (v n).slice s (0 : ChordInterval)) atTop
        (𝓝 (input.val chordStart))
      simpa only [Function.comp_def, chordFlowStraightenedChord_apply] using hIn
    exact le_of_tendsto (hlim.dist tendsto_const_nhds)
      (Eventually.of_forall fun s ↦ (hn s 0).le)
  obtain ⟨ψ, Q, hpψ, hpzero, _, hQ₀, hQ₁, hψ₀, hψ₁, hForm⟩ :=
    exists_chordFlow_endDarbouxChart P hω hnd output
  obtain ⟨R, hR, hRψ⟩ := Metric.isOpen_iff.1 ψ.open_source (p : M) hpψ
  let K := closedBall (p : M) (R / 2)
  have hKψ : K ⊆ ψ.source := (closedBall_subset_ball (half_lt_self hR)).trans hRψ
  obtain ⟨C, hC, hChart⟩ := exists_nativeStrip_chart_gradientBound
    he.isEmbedding he' ψ (isCompact_closedBall _ _) hKψ (D := D)
  have hMap : ∀ᶠ n in atTop, MapsTo (w n) closedStrip K := by
    filter_upwards [hNear (R / 2) (half_pos hR)] with n hn z hz
    exact ball_subset_closedBall (show w n z ∈ ball (p : M) (R / 2) from
      (hValue n z.1 ⟨z.2, hz⟩) ▸ (hn z.1 ⟨z.2, hz⟩))
  filter_upwards [hMap, hgrad] with n hn hGn hNonstationary
  have hZero : (u n).energy = 0 := by
    refine hamiltonianStrip_energy_eq_zero_of_bounded_cut P hω ψ hForm hQ₀ hQ₁ hψ₀ hψ₁
      (u n) (hn.mono_right hKψ)
      (straightened_chart_values_shrink hω (u n) ψ (p : M) hpψ hpzero hSame rfl)
      (B := C * max B 0) (mul_nonneg hC.le (le_max_right _ _)) ?_
    intro a b hab s hs t ht
    have hs' : s ∈ Icc a b := by
      rcases Set.mem_insert_iff.1 hs with rfl | heq
      · exact left_mem_Icc.2 hab.le
      rw [mem_singleton_iff.1 heq]
      exact right_mem_Icc.2 hab.le
    have hz : (s, t) ∈ Icc a b ×ˢ T := ⟨hs', ht⟩
    have hOp := hChart (v n) hab (hn.mono_left (fun _ h ↦ h.2)) (s, t) hz
    have hG := hGn (Complex.equivRealProdCLM.symm (s, t)) ht (mem_univ _)
    have hD : ‖fderivWithin ℝ (ψ ∘ w n) (Icc a b ×ˢ T) (s, t)‖ ≤ C * max B 0 :=
      hOp.trans (mul_le_mul_of_nonneg_left (hG.trans (le_max_left _ _)) hC.le)
    exact (ContinuousLinearMap.le_opNorm _ (0, 1)).trans (by
      simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] using hD)
  exact ((u n).energy_pos_of_nonstationary_hamiltonian hNonstationary).ne' hZero

/-- For any two actual chords, a fixed nondegenerate pair has a positive
lower bound on its nonstationary strip energy. -/
theorem exists_hamiltonianStrip_analytic_energyGap_at_chords
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hdisc : IsDiscrete (L₀ ∩ L₁'))
    (input output : HamiltonianChord P L₀ L₁) :
    ∃ η > (0 : ℝ), ∀ u : Strip P input output, u.Nonstationary → η ≤ u.energy := by
  classical
  by_contra! h
  have hinv (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose u hu hE using fun n : ℕ ↦ h _ (hinv n)
  have hBound (n : ℕ) : (u n).energy ≤ 1 := by
    have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact (hE n).le.trans ((div_le_one (by positivity)).2 hN)
  have hZero : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (u n).energy_nonneg) (fun n ↦ (hE n).le)
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hMass (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s : ℝ,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε := by
    filter_upwards [hZero.eventually (gt_mem_nhds hε)] with n hn s
    have hm := setIntegral_le_integral (u n).integrable_complexDensity
      (Eventually.of_forall (u n).complexDensity_nonneg)
      (s := affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2))
    rw [(u n).integral_complexDensity] at hm
    exact hm.trans_lt hn
  obtain ⟨n, hn⟩ := (eventually_hamiltonianStrip_stationary_of_all_windows_small
    P he he' hω hnd hdisc u hBound hMass).exists
  exact hn (hu n)

/-- Finitely many actual chords give one positive energy gap for the full
native moduli of a fixed pair, including when the chord type is empty. -/
theorem exists_hamiltonianStrip_analytic_energyGap
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hFinite : Finite (HamiltonianChord P L₀ L₁)) :
    ∃ η > (0 : ℝ), ∀ (input output : HamiltonianChord P L₀ L₁) (u : Strip P input output),
      u.Nonstationary → η ≤ u.energy := by
  classical
  let _ := hFinite
  let _ : Finite (chordInitialPoints P L₀ L₁) :=
    Finite.of_equiv (HamiltonianChord P L₀ L₁) (chordInitialEquiv P hω.isNondegenerate)
  have hDisc : IsDiscrete (L₀ ∩ L₁') :=
    (Set.toFinite (chordInitialPoints P L₀ L₁)).isDiscrete
  let R := HamiltonianChord P L₀ L₁ × HamiltonianChord P L₀ L₁
  have hBounds (x : R) := exists_hamiltonianStrip_analytic_energyGap_at_chords
    P he he' hω hnd hDisc x.1 x.2
  choose d hd hGap using hBounds
  have hNear : ∀ᶠ z : ℝ in 𝓝 0, ∀ x : R, z < d x :=
    eventually_all.2 fun x ↦ gt_mem_nhds (hd x)
  obtain ⟨r, hr, hAll⟩ := Metric.mem_nhds_iff.1 hNear
  refine ⟨r / 2, half_pos hr, fun input output u hu ↦ ?_⟩
  have hm : r / 2 ∈ ball (0 : ℝ) r := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact (hAll hm (input, output)).le.trans (hGap (input, output) u hu)

end JainFirst.Floer.V4
