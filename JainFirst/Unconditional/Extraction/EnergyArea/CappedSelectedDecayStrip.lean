module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
public import JainFirst.Floer.V4.PairExistence.ChordEndChartRates
public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.Polygon

/-! Closed-strip end decay in arbitrary centred coordinates and under a source translation. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Pointwise Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Iₚ" => 𝓘(ℝ, Point)

theorem cappedEnd_product_eq_closedStrip : S = closedStrip := by
  ext q
  exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨mem_univ _, hq⟩⟩

theorem cappedEnd_uniqueDiffOn_closedStrip : UniqueDiffOn ℝ closedStrip := by
  rw [← cappedEnd_product_eq_closedStrip]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

section Translation

variable {M W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem endStrip_vadd (c : ℝ) : (c, (0 : ℝ)) +ᵥ closedStrip = closedStrip := by
  rw [← Set.image_vadd]
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    change 0 + r.2 ∈ T
    rw [zero_add]
    exact hr
  · intro hq
    refine ⟨(q.1 - c, q.2), hq, ?_⟩
    apply Prod.ext
    · change c + (q.1 - c) = q.1
      ring
    · change 0 + q.2 = q.2
      exact zero_add _

/-- Longitudinal translation of the closed strip preserves the within derivative. -/
theorem cappedEnd_fderivWithin_translate (f : Point → W) (c : ℝ) (q : Point) :
    fderivWithin ℝ (fun p ↦ f (p.1 + c, p.2)) closedStrip q =
      fderivWithin ℝ f closedStrip (q.1 + c, q.2) := by
  have he (p : Point) : (p.1 + c, p.2) = p + (c, 0) := Prod.ext rfl (add_zero _).symm
  simp_rw [he]
  rw [fderivWithin_comp_add_right, endStrip_vadd]

/-- A fixed longitudinal shift and equality on the two closed sides preserve a C¹ rate. -/
theorem exists_cappedEndDecay_translate
    (w v : Point → M) (ψ : M → W) (source : Set M) (out : Bool) (c : ℝ)
    (heq : EqOn w (fun p ↦ v (p.1 + c, p.2)) closedStrip) {κ C : ℝ}
    (hκ : 0 < κ) (hC : 0 < C)
    (h : ∀ᶠ s in endFilter out, ∀ t ∈ T, v (s, t) ∈ source ∧
      ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) closedStrip (s, t)‖ ≤
        C * Real.exp (-κ * |s|)) :
    ∃ B > (0 : ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ T, w (s, t) ∈ source ∧
      ‖ψ (w (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ w) closedStrip (s, t)‖ ≤
        B * Real.exp (-κ * |s|) := by
  let B := C * Real.exp (κ * |c|)
  have hshift : Tendsto (fun s : ℝ ↦ s + c) (endFilter out) (endFilter out) := by
    cases out
    · exact tendsto_atTop_add_const_right atTop c tendsto_id
    · exact tendsto_atBot_add_const_right atBot c tendsto_id
  refine ⟨B, mul_pos hC (Real.exp_pos _), ?_⟩
  filter_upwards [hshift.eventually h] with s hs t ht
  have hz : (s, t) ∈ closedStrip := ht
  have hw : w (s, t) = v (s + c, t) := heq hz
  have hd : fderivWithin ℝ (ψ ∘ w) closedStrip (s, t) =
      fderivWithin ℝ (ψ ∘ v) closedStrip (s + c, t) := by
    have hc : EqOn (fun p : Point ↦ (ψ ∘ v) (p.1 + c, p.2)) (ψ ∘ w) closedStrip :=
      fun p hp ↦ congrArg ψ (heq hp).symm
    exact (fderivWithin_congr' hc hz).symm.trans
      (cappedEnd_fderivWithin_translate (ψ ∘ v) c (s, t))
  rw [hw, hd]
  refine ⟨(hs t ht).1, (hs t ht).2.trans ?_⟩
  have ha : |s| ≤ |s + c| + |c| := by
    simpa only [add_sub_cancel_right] using abs_sub (s + c) c
  have hb : -κ * |s + c| ≤ κ * |c| + -κ * |s| := by
    linarith [mul_le_mul_of_nonneg_left ha hκ.le]
  change _ ≤ (C * Real.exp (κ * |c|)) * _
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hC.le

end Translation

section ChartChange

variable {E : Type} [Fintype E]
variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)

private theorem exists_chartC1_of_reference
    {w : Point → Mₛ} (hw : ContMDiffOn Iₚ Iₛ ∞ w S) (out : Bool) {x : Mₛ}
    (hlim : Tendsto w (endFilter out ×ˢ 𝓟 T) (𝓝 x))
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, A) Mₛ A ∞)
    (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Mₛ W ∞)
    (hψ : x ∈ ψ.source) (hχ : x ∈ χ.source) (hzψ : ψ x = 0) (hzχ : χ x = 0)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (h : ∀ᶠ s in endFilter out, ∀ t ∈ T,
      ‖ψ (w (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ w) S (s, t)‖ ≤
        C * Real.exp (-κ * |s|)) :
    ∃ B > (0 : ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ T, w (s, t) ∈ χ.source ∧
      ‖χ (w (s, t))‖ + ‖fderivWithin ℝ (χ ∘ w) S (s, t)‖ ≤
        B * Real.exp (-κ * |s|) := by
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hjet : ∀ j ≤ (1 : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in endFilter out, ∀ t ∈ T,
      ‖iteratedFDerivWithin ℝ j (ψ ∘ w) S (s, t)‖ ≤ K * Real.exp (-κ * |s|) := by
    intro j hj
    refine ⟨C, hC, h.mono fun s hs t ht ↦ ?_⟩
    rcases j with _ | j
    · rw [norm_iteratedFDerivWithin_zero]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)
    · have hzero : j = 0 := by omega
      subst j
      change ‖iteratedFDerivWithin ℝ 1 (ψ ∘ w) S (s, t)‖ ≤ _
      rw [norm_iteratedFDerivWithin_one _ (huniq _ ⟨mem_univ _, ht⟩)]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht)
  obtain ⟨B₀, hB₀, hb₀⟩ := exists_centered_stripEnd_chart_jet_le_exp hψ hχ hzψ hzχ hw out hlim
    hκ (show T ⊆ T from Subset.rfl) 0 (fun j hj ↦ hjet j (hj.trans zero_le_one))
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_centered_stripEnd_chart_jet_le_exp hψ hχ hzψ hzχ hw out hlim
    hκ (show T ⊆ T from Subset.rfl) 1 hjet
  have hmem := eventually_prod_principal_iff.mp (hlim.eventually (χ.open_source.mem_nhds hχ))
  refine ⟨B₀ + B₁ + 1, by linarith, ?_⟩
  filter_upwards [hb₀, hb₁, hmem] with s hs₀ hs₁ hs t ht
  have h₀ := hs₀ t ht
  have h₁ := hs₁ t ht
  rw [norm_iteratedFDerivWithin_zero] at h₀
  rw [norm_iteratedFDerivWithin_one _ (huniq _ ⟨mem_univ _, ht⟩)] at h₁
  refine ⟨hs t ht, (add_le_add h₀ h₁).trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

end ChartChange

section SelectedStrip

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option Floer.V2.Label
local notation "D" => Polygon.selectedGeometry G φ

/-- Both straightened strip ends have a positive C¹ rate in any centred end chart. -/
theorem exists_cappedSelectedStripEnd_decay (a : Λ) (X Y : Label)
    {input output : (D a).Generators X Y} (u : Strip ((D a).pairData X Y) input output)
    (out : Bool) (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Mₛ W ∞)
    (hχ : (if out then output else input).val chordStart ∈ χ.source)
    (hzχ : χ ((if out then output else input).val chordStart) = 0) :
    let w := stripMap (chordFlowStraightenedMap (hσ).isNondegenerate u)
    ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ T, w (s, t) ∈ χ.source ∧
      ‖χ (w (s, t))‖ + ‖fderivWithin ℝ (χ ∘ w) closedStrip (s, t)‖ ≤
        C * Real.exp (-κ * |s|) := by
  let w := stripMap (chordFlowStraightenedMap (hσ).isNondegenerate u)
  let g := if out then output else input
  have hHam : ∀ X Y : Label, ((D a).pairData X Y).hamiltonian =
      (roundGraphHeightPairData G φ X Y).hamiltonian := by
    intro X Y
    rw [Polygon.selectedGeometry_pairData]
    exact Polygon.selectedPair_hamiltonian G φ X Y
  have hRound : RoundGraphChordGraphNeighborhoods G (D a).pairData := by
    rw [Polygon.selectedGeometry_pairData]
    exact Polygon.selectedPair_roundNeighborhoods G φ
  obtain ⟨ψ, hψ, hzψ, γ, hγ, hdec⟩ := exists_roundGraphRelativePair_commonEndC1
    G φ (D a).pairData hHam hRound X Y g out
  let rate := γ / 2
  have hrate : 0 < rate := half_pos hγ
  have hdecay : ∃ C > (0 : ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ T, w (s, t) ∈ ψ.source ∧
      ‖ψ (w (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ w) S (s, t)‖ ≤
        C * Real.exp (-rate * |s|) := by
    cases out
    · exact hdec output u rate hrate (half_lt_self hγ)
    · exact hdec input u rate hrate (half_lt_self hγ)
  obtain ⟨C, hC, hC'⟩ := hdecay
  have hs : ContMDiffOn Iₚ Iₛ ∞ w S := by
    rw [cappedEnd_product_eq_closedStrip]
    exact chordFlowStraightenedMap_smooth (hσ).isNondegenerate u
  have hlim := chordFlowStraightened_tendsto_end (hσ) u out
  change ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ T, w (s, t) ∈ χ.source ∧
      ‖χ (w (s, t))‖ + ‖fderivWithin ℝ (χ ∘ w) closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|)
  rw [← cappedEnd_product_eq_closedStrip]
  refine ⟨rate, hrate, exists_chartC1_of_reference hs out hlim ψ χ hψ hχ hzψ hzχ hrate hC.le ?_⟩
  exact hC'.mono fun _ hs t ht ↦ (hs t ht).2

end SelectedStrip
end JainFirst.Unconditional.Extraction.EnergyArea
