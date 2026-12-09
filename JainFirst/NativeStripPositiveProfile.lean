module

public import JainFirst.GraphNativeStripPrincipalLevel
public import JainFirst.NativeStripStationaryMass
public import JainFirst.NativeStripShiftMass
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A persistent native window produces one separated-energy profile -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section EnergyExhaustion

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The actual physical mass over fixed compact windows exhausts the full
native energy, with the original density and boundary normalization. -/
theorem Strip.tendsto_native_ball_window_mass (u : Strip P input output) :
    Tendsto (fun n : ℕ ↦ ∫ z in complexStrip ∩ closedBall 0 ((n : ℝ) + 1),
      u.complexDensity z) atTop (𝓝 u.energy) := by
  let K (n : ℕ) := complexStrip ∩ closedBall (0 : ℂ) ((n : ℝ) + 1)
  have hU : (⋃ n, K n) = complexStrip := by
    ext z
    constructor
    · exact fun hz ↦ (mem_iUnion.1 hz).choose_spec.1
    intro hz
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.2 ⟨n, hz, mem_closedBall_zero_iff.2
      (hn.le.trans (le_add_of_nonneg_right zero_le_one))⟩
  have hK : Monotone K := by
    intro m n hmn
    exact inter_subset_inter_right _ (closedBall_subset_closedBall
      (add_le_add_left (Nat.cast_le.2 hmn) 1))
  have hInt : IntegrableOn u.complexDensity (⋃ n, K n) :=
    u.integrable_complexDensity.integrableOn
  have h := tendsto_setIntegral_of_monotone
    (fun n ↦ isClosed_complexStrip.measurableSet.inter measurableSet_closedBall) hK hInt
  have hD : complexStrip.indicator u.complexDensity = u.complexDensity := by
    funext z
    by_cases hz : z ∈ complexStrip
    · exact indicator_of_mem hz _
    rw [indicator_of_notMem hz, Strip.complexDensity, indicator_of_notMem (s := _)]
    exact fun h ↦ hz (Ioo_subset_Icc_self h)
  have he : (∫ z in complexStrip, u.complexDensity z) = u.energy := by
    rw [← integral_indicator isClosed_complexStrip.measurableSet, hD, u.integral_complexDensity]
  rwa [hU, he] at h

end EnergyExhaustion

namespace V4

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "ω" => sphereProductForm (Dart E)
local notation "L" X => V2.decoratedLabels G X

include φ in
/-- Persistent positive mass at arbitrary real translates gives an actual
filled level with either a concentration point or a nonstationary strip.
One fixed accounting window carries a common positive cost on the chosen
subsequence. The cost depends on the pair and its nonstationary energy gap,
and is independent of the persistent window's size and positive lower bound. -/
theorem exists_graphNativeStrip_profile_of_positive_window
    (P : StripData ω) (X Y : Option V2.Label)
    (hFinite : Finite (HamiltonianChord P (L X) (L Y)))
    {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ {input output : HamiltonianChord P (L X) (L Y)} (u : Strip P input output),
      u.Nonstationary → δ ≤ u.energy) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P (L X) (L Y)}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ k, (u k).energy ≤ A) →
      ∀ c : ℕ → ℝ, ∀ {r m : ℝ}, 0 < m →
      (∀ᶠ k in atTop, m ≤ ∫ z in affineFootprint (c k : ℂ) 1 (complexStrip ∩ closedBall 0 r),
        (u k).complexDensity z) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (input' output' : HamiltonianChord P (L X) (L Y))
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
          (sphereProductForm_isSymplectic (Dart E)) ((u (σ k)).longitudinalShift (c (σ k)))).complexMap)
          (chordFlowStraightenedStrip (sphereProductForm_isSymplectic (Dart E)) v).complexMap
          atTop (complexStrip \ ↑Z) ∧
        (∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ k, ∀ z ∈ K,
          ‖fderivWithin ℝ (sphereProductInclusion (Dart E) ∘ (chordFlowStraightenedStrip
            (sphereProductForm_isSymplectic (Dart E)) ((u (σ k)).longitudinalShift (c (σ k)))).complexMap)
            complexStrip z‖ ≤ C) ∧
        (∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          Tendsto (fun k ↦ ∫ z in affineFootprint (c (σ k) : ℂ) 1 K, (u (σ k)).complexDensity z)
            atTop (𝓝 (∫ z in K, v.complexDensity z))) := by
  obtain ⟨d, hd, hExtract⟩ := exists_graphNativeStrip_principal_level G φ P X Y hFinite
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
        (sphereProductForm_isSymplectic (Dart E)) v hNeg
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

end V4
end JainFirst.Floer
