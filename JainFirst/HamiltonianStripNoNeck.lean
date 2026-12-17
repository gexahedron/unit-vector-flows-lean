module

public import JainFirst.NativeStripLocallySmallNeck
public import JainFirst.NativeStripNoNeckAction
public import JainFirst.NativeStripChartGradient
public import JainFirst.NativeStripLimitChords
public import JainFirst.Floer.V5.Native.Compactness2Necks
public import JainFirst.Floer.V4.PairExistence.StripParameterInverse
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-!
# Actual no-neck energy from uniformly small native windows

A confined gap begins at an actual straightened chord. Uniform local area
gives uniform slice width and embedded derivative control. The true chart
derivative bound transfers the latter through the cuts before Stokes.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "T" => Icc (0 : ℝ) 1
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} (P : StripData form) {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {input output : HamiltonianChord P L₀ L₁}

/-- Uniformly vanishing local mass and a genuine chord at one cut give
vanishing total physical neck energy. Full interval confinement and bounded
cut derivatives are deduced from the actual native strips. -/
theorem tendsto_hamiltonianStrip_neck_energy_zero_of_local_mass
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    (p : ↥(L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    {σ : SymplecticForm V} (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hp : (p : M) ∈ ψ.source) (hp₀ : ψ p = 0)
    (hForm : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {Q₀ Q₁ : Submodule ℝ V} (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁)
    (u : ℕ → Strip P input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, a n < b n)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε)
    (hstart : TendstoUniformlyOn
      (fun n (t : ChordInterval) ↦ (chordFlowStraightenedStrip hω (u n)).map
        (stripParameter (a n), t)) (fun _ ↦ (p : M)) atTop univ) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T, stripDensity P (u n).map z)
      atTop (𝓝 0) := by
  let u' (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let v (n : ℕ) := stripMap (u' n).map
  let D := chordFlowStraightenedData P hω
  have hL₁' : chordFlow P 0 1 ⁻¹' L₁ = range (chordFlow P 1 0 ∘ j₁) := by
    rw [hL₁, chordFlowReverse_range P hω j₁]
  have hj₁' := chordFlowReverse_lagrangianEmbedding P hω hj₁ 1
  have hA' (n : ℕ) : (u' n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n)
  have hMass' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u' n).complexDensity z) < ε := by
    simpa only [u', chordFlowStraightenedStrip_complexDensity] using hMass
  obtain ⟨hwidth, B, hgrad⟩ := nativeStrip_locallySmallNeck_controls he he' hω
    hj₀ hj₁' hL₀ hL₁' u' (fun _ _ ↦ rfl) hA' hMass'
  let U (n : ℕ) : C(ℝ × ChordInterval, M) :=
    (⟨(u' n).slice, (u' n).continuous_slice⟩ : C(ℝ, C(ChordInterval, M))).uncurry
  have hread (n : ℕ) (s : ℝ) (t : ChordInterval) :
      U n (s, t) = (u' n).complexMap ((s : ℂ) + (t : ℝ) • Complex.I) := by
    rw [← equivRealProdCLM_symm_eq_stripPoint]
    change (u' n).map (stripParameter s, t) =
      stripMap (u' n).map (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm (s, (t : ℝ))))
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    change (u' n).map (stripParameter s, t) = (u' n).map (stripParameter s, chordParameter (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    rw [ht]
  have hR₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hR₁ : IsClosed (chordFlow P 0 1 ⁻¹' L₁) :=
    hL₁' ▸ (isCompact_range hj₁'.isEmbedding.continuous).isClosed
  have hConf := V5_1.NativeCompactness.whole_neck_tendsto_of_slice_width
    hR₀ hR₁ hDisc p U a b
    (fun k s _ ↦ ⟨(u' k).atLower (stripParameter s), (u' k).atUpper (stripParameter s)⟩)
    hstart (fun δ hδ ↦ by
      filter_upwards [hwidth δ hδ] with n hn s hs t
      rw [hread n s t, hread n s 0]
      simpa using hn s hs (t : ℝ) t.property)
  obtain ⟨R, hR, hRψ⟩ := Metric.isOpen_iff.1 ψ.open_source (p : M) hp
  let K := closedBall (p : M) (R / 2)
  have hKψ : K ⊆ ψ.source := (closedBall_subset_ball (half_lt_self hR)).trans hRψ
  obtain ⟨C, hC, hChart⟩ := exists_nativeStrip_chart_gradientBound he.isEmbedding he'
    ψ (isCompact_closedBall _ _) hKψ (D := D)
  have hV (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ closedStrip) :
      v n z = U n (z.1, (⟨z.2, hz⟩ : ChordInterval)) := by
    change (u' n).map (stripParameter z.1, chordParameter z.2) =
      (u' n).map (stripParameter z.1, (⟨z.2, hz⟩ : ChordInterval))
    have ht : chordParameter z.2 = (⟨z.2, hz⟩ : ChordInterval) := projIcc_of_mem zero_le_one hz
    rw [ht]
  have hKmap : ∀ᶠ n in atTop, MapsTo (v n) (Icc (a n) (b n) ×ˢ T) K := by
    filter_upwards [hConf (R / 2) (half_pos hR)] with n hn z hz
    rw [hV n z hz.2]
    exact ball_subset_closedBall (hn z.1 hz.1 ⟨z.2, hz.2⟩)
  let B' := C * max B 0
  let S := ‖σ.toBilinForm.toContinuousBilinearMap‖
  have hB' : 0 ≤ B' := mul_nonneg hC.le (le_max_right _ _)
  have hS : 0 ≤ S := norm_nonneg σ.toBilinForm.toContinuousBilinearMap
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let r := ε / (1 + S * B')
  have hr : 0 < r := div_pos hε (by positivity)
  have hsmall : S * r * B' < ε := by
    calc
      _ = (S * B') * r := by ring
      _ < (1 + S * B') * r := mul_lt_mul_of_pos_right (by linarith) hr
      _ = ε := by dsimp [r]; field_simp
  have hψc := (ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hp)).tendsto
  have hΨ : ∃ ρ > 0, ∀ y ∈ ball (p : M) ρ, ‖ψ y‖ < r := by
    have hnear := hψc.eventually (Metric.ball_mem_nhds (ψ p) hr)
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhds_iff.1 hnear
    refine ⟨ρ, hρ, fun y hy ↦ ?_⟩
    have h : ψ y ∈ ball (ψ p) r := hρ' hy
    rw [hp₀] at h
    exact mem_ball_zero_iff.1 h
  obtain ⟨ρ, hρ, hnorm⟩ := hΨ
  filter_upwards [hab, hKmap, hgrad, hConf ρ hρ] with n hn hKn hGn hCn
  rw [Real.dist_eq, sub_zero]
  refine (abs_hamiltonianStrip_neck_mass_le_cut_product P hω ψ hForm hQ₀ hQ₁ hψ₀ hψ₁
    (u n) hn hr.le (hKn.mono_right hKψ) ?_).trans_lt hsmall
  intro s hs t ht
  have hs' : s ∈ Icc (a n) (b n) := by
    rcases Set.mem_insert_iff.1 hs with rfl | hz
    · exact left_mem_Icc.2 hn.le
    · rw [mem_singleton_iff.1 hz]
      exact right_mem_Icc.2 hn.le
  have hz : (s, t) ∈ Icc (a n) (b n) ×ˢ T := ⟨hs', ht⟩
  refine ⟨?_, ?_⟩
  · change ‖ψ (v n (s, t))‖ ≤ r
    rw [hV n (s, t) ht]
    exact (hnorm _ (hCn s hs' ⟨t, ht⟩)).le
  have hOp := hChart (u' n) hn hKn (s, t) hz
  have hG := hGn (Complex.equivRealProdCLM.symm (s, t)) ht hs'
  have hOp' : ‖fderivWithin ℝ (ψ ∘ v n) (Icc (a n) (b n) ×ˢ T) (s, t)‖ ≤ B' :=
    hOp.trans (mul_le_mul_of_nonneg_left (hG.trans (le_max_left _ _)) hC.le)
  exact (ContinuousLinearMap.le_opNorm _ (0, 1)).trans (by
    simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] using hOp')

end JainFirst.Floer.V4
