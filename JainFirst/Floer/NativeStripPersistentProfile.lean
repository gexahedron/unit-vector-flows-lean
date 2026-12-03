module

public import JainFirst.NativeStripPrincipalLevel
public import JainFirst.NativeStripPositiveProfile
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# Uniform promotion of a persistent actual strip window

A window with positive mass has a native principal-level limit or a real
concentration point. Either one pays a uniform positive cost on some fixed
window. The argument works for the true literal intermediate graph supports,
not only for a decorated extreme graph pair or a particular height function.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- The selected common promotion cost depends only on the native datum
and the uniform nonstationary energy gap, not the initial window or bound. -/
theorem exists_nativeStrip_profile_of_positive_window
    (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (chordInitialPoints P L₀ L₁))
    {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output),
      u.Nonstationary → δ ≤ u.energy) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ k, (u k).energy ≤ A) →
      ∀ c : ℕ → ℝ, ∀ {r m : ℝ}, 0 < m →
      (∀ᶠ k in atTop, m ≤ ∫ z in affineFootprint (c k : ℂ) 1 (complexStrip ∩ closedBall 0 r),
        (u k).complexDensity z) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (input' output' : HamiltonianChord P L₀ L₁)
        (v : Strip P input' output') (R : ℝ), StrictMono σ ∧ 0 < R ∧ ↑Z ⊆ complexStrip ∧
        (Z.Nonempty ∨ v.Nonstationary) ∧
        (∀ᶠ k in atTop, χ ≤ ∫ z in affineFootprint (c (σ k) : ℂ) 1
          (complexStrip ∩ closedBall 0 R), (u (σ k)).complexDensity z) ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ k in atTop, χ ≤
          ∫ w in affineFootprint (c (σ k) : ℂ) 1 (ball z r ∩ complexStrip),
            (u (σ k)).complexDensity w) ∧
        TendstoLocallyUniformlyOn (fun k ↦ ((u (σ k)).longitudinalShift (c (σ k))).complexMap)
          v.complexMap atTop (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun k ↦ (chordFlowStraightenedStrip
          hω ((u (σ k)).longitudinalShift (c (σ k)))).complexMap)
          (chordFlowStraightenedStrip hω v).complexMap
          atTop (complexStrip \ ↑Z) ∧
        (∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ k, ∀ z ∈ K,
          ‖fderivWithin ℝ (e ∘ (chordFlowStraightenedStrip
            hω ((u (σ k)).longitudinalShift (c (σ k)))).complexMap)
            complexStrip z‖ ≤ C) ∧
        (∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          Tendsto (fun k ↦ ∫ z in affineFootprint (c (σ k) : ℂ) 1 K, (u (σ k)).complexDensity z)
            atTop (𝓝 (∫ z in K, v.complexDensity z))) := by
  obtain ⟨d, hd, hExtract⟩ := exists_hamiltonianStrip_principal_level P hω he he'
    hj₀ hj₁ hL₀ hL₁ hDisc
  let χ := min d (δ / 2)
  refine ⟨χ, lt_min hd (half_pos hδ), ?_⟩
  intro input output u A hA c r m hm hMass
  let w (k : ℕ) := (u k).longitudinalShift (c k)
  have hw (k : ℕ) : (w k).energy ≤ A :=
    ((u k).longitudinalShift_energy (c k)).trans_le (hA k)
  obtain ⟨σ, Z, p, q, v, hσ, hZ, _, hZmass, hVal, hStraight, hGrad, _, hLocal⟩ := hExtract w hw
  let K (R : ℝ) := complexStrip ∩ closedBall (0 : ℂ) R
  have hK (R : ℝ) : IsCompact (K R) := (isCompact_closedBall _ _).inter_left isClosed_complexStrip
  have hMass' (U : Set ℂ) (hU : MeasurableSet U) (k : ℕ) :
      (∫ z in U, (w (σ k)).complexDensity z) =
        ∫ z in affineFootprint (c (σ k) : ℂ) 1 U, (u (σ k)).complexDensity z :=
    (u (σ k)).longitudinalShift_mass (c (σ k)) hU
  have hCost : ∃ R > (0 : ℝ), (Z.Nonempty ∨ v.Nonstationary) ∧
      ∀ᶠ k in atTop, χ ≤ ∫ z in K R, (w (σ k)).complexDensity z := by
    by_cases hZne : Z.Nonempty
    · obtain ⟨z, hz⟩ := hZne
      let R := ‖z‖ + 1
      have hR : 0 < R := by dsimp [R]; positivity
      refine ⟨R, hR, Or.inl ⟨z, hz⟩, ?_⟩
      have hSub : ball z 1 ∩ complexStrip ⊆ K R := by
        intro w hw
        refine ⟨hw.2, mem_closedBall_zero_iff.2 ?_⟩
        have h := dist_triangle w z 0
        rw [dist_zero_right, dist_zero_right] at h
        have h' := mem_ball.1 hw.1
        dsimp [R]
        linarith
      filter_upwards [hZmass z hz 1 one_pos] with k hk
      exact (min_le_left _ _).trans (hk.trans (setIntegral_mono_set
        (w (σ k)).integrable_complexDensity.integrableOn
        (Eventually.of_forall (w (σ k)).complexDensity_nonneg)
        (Eventually.of_forall hSub)))
    have hZe : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hZne
    have hSub (R : ℝ) : K R ⊆ complexStrip \ (Z : Set ℂ) := by
      rw [hZe, Finset.coe_empty, sdiff_empty]
      exact inter_subset_left
    have hV : v.Nonstationary := by
      by_contra hNeg
      have hZero := hamiltonianStrip_complexDensity_eq_zero_of_stationary
        hω v hNeg
      have h := hLocal (K r) (hK r) (hSub r)
      simp only [hZero, Pi.zero_apply, integral_zero] at h
      have hOrig := hσ.tendsto_atTop.eventually hMass
      have hSmall := h.eventually (gt_mem_nhds hm)
      obtain ⟨k, hk, hk'⟩ := (hOrig.and hSmall).exists
      exact (not_lt_of_ge ((hMass' (K r) (hK r).measurableSet k).symm ▸ hk)) hk'
    have hmid : δ / 2 < v.energy := (half_lt_self hδ).trans_le (hGap v hV)
    obtain ⟨k, hk⟩ := (v.tendsto_native_ball_window_mass.eventually (lt_mem_nhds hmid)).exists
    let R := (k : ℝ) + 1
    refine ⟨R, by dsimp [R]; positivity, Or.inr hV, ?_⟩
    filter_upwards [(hLocal (K R) (hK R) (hSub R)).eventually (lt_mem_nhds hk)] with n hn
    exact (min_le_right _ _).trans hn.le
  obtain ⟨R, hR, hEssential, hCost'⟩ := hCost
  refine ⟨σ, Z, p, q, v, R, hσ, hR, hZ, hEssential, ?_, ?_, hVal, hStraight, hGrad, ?_⟩
  · filter_upwards [hCost'] with k hk
    rwa [← hMass' (K R) (hK R).measurableSet k]
  · intro z hz r hr
    filter_upwards [hZmass z hz r hr] with k hk
    rw [← hMass' (ball z r ∩ complexStrip) (measurableSet_ball.inter isClosed_complexStrip.measurableSet) k]
    exact (min_le_left _ _).trans hk
  intro U hU hSub
  exact (hLocal U hU hSub).congr (hMass' U hU.measurableSet)


end JainFirst.Floer.V4
