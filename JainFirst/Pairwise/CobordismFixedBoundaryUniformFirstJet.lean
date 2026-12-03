module

public import JainFirst.Pairwise.CobordismFixedBoundaryStripMeanValue
public import JainFirst.StripEndConvergence
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain

/-!
# Uniform first derivatives at the actual noncompact zero-H ends

The compactified limit confines every sufficiently far window to the
same two local target charts. Finite actual energy makes the windows
small at a single positive radius, and the localized estimates apply
right up to either brane without requiring compact global carriers.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {input output : HamiltonianChord A (range j₀) (range j₁)}

/-- The actual closed-strip gradient is uniformly bounded on the full
width of either zero-H end. This is obtained from the native finite-energy
strip and its constant end, not supplied as a decay or regularity premise. -/
theorem exists_cobordismFixedBoundary_uniformAmbientFirstJet
    (hω : form.IsNondegenerate) (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    {ι : M → W} (hι : ContMDiff I 𝓘(ℝ, W) 1 ι)
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁}
    (h₀ : j₀ p = (if out then output else input).val chordStart)
    (h₁ : j₁ q = (if out then output else input).val chordStart) :
    ∃ R ≥ (0 : ℝ), ∃ B > (0 : ℝ), ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R else R ≤ s) →
      ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip (s, t)‖ ≤ B := by
  obtain ⟨O₀, δ₀, C₀, ρ₀, hO₀, hx₀, hδ₀, hC₀, hρ₀, hρ₀₄, hSE₀⟩ :=
    exists_cobordismFixedBoundary_localHalfMeanValue (A := A) hω hL₀ p hι false
  obtain ⟨O₁, δ₁, C₁, ρ₁, hO₁, hx₁, hδ₁, hC₁, hρ₁, hρ₁₄, hSE₁⟩ :=
    exists_cobordismFixedBoundary_localHalfMeanValue (A := A) hω hL₁ q hι true
  let O := O₀ ∩ O₁
  let v := stripMap u.map
  let e := stripDensity A u.map
  let g := if out then output else input
  let δ := min δ₀ δ₁
  let r := min (min ρ₀ ρ₁) (δ / 4)
  let C := max C₀ C₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  have hr : 0 < r := lt_min (lt_min hρ₀ hρ₁) (by positivity)
  have hr₀ : r ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₄ : r ≤ 1 / 4 := hr₀.trans hρ₀₄
  have hrδ : r ≤ δ / 4 := min_le_right _ _
  have hrsq : r ^ 2 < δ / 2 := by
    have hh := mul_nonneg hr.le (sub_nonneg.mpr (show r ≤ 1 from hr₄.trans (by norm_num)))
    nlinarith
  have hface (t : ℝ) (_ : t ∈ Width) : g.val (chordParameter t) ∈ O := by
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g]
    exact ⟨h₀ ▸ hx₀, h₁ ▸ hx₁⟩
  obtain ⟨R₀, hR₀, hNear⟩ := u.exists_end_mapsTo_of_isOpen out isCompact_Icc (hO₀.inter hO₁) hface
  have hopen : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [openStrip])
  have he : IntegrableOn e ((univ : Set ℝ) ×ˢ Width) := by
    have hμ : (volume : Measure Point).restrict openStrip = volume.restrict ((univ : Set ℝ) ×ˢ Width) := by
      rw [hopen, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        restrict_Ioo_eq_restrict_Icc]
    rw [IntegrableOn, ← hμ]
    exact u.finiteEnergy
  have hTail := tendsto_stripTailIntegrals_zero he
  let X (s : ℝ) : Set ℝ := if out then Iic s else Ici s
  have hSmall : ∃ R₁ ≥ (0 : ℝ), ∀ s : ℝ, (if out then s ≤ -R₁ else R₁ ≤ s) →
      (∫ y in X s ×ˢ Width, e y) < δ / 2 := by
    have hsmall := gt_mem_nhds (half_pos hδ)
    cases out
    · obtain ⟨b, hb⟩ := eventually_atTop.1 (hTail.1.eventually hsmall)
      exact ⟨max 0 b, le_max_left _ _, fun s hs ↦ hb s ((le_max_right _ _).trans hs)⟩
    · obtain ⟨b, hb⟩ := eventually_atBot.1 (hTail.2.eventually hsmall)
      exact ⟨max 0 (-b), le_max_left _ _, fun s hs ↦ hb s
        (hs.trans (by simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-b))))⟩
  obtain ⟨R₁, hR₁, hSmall⟩ := hSmall
  let R' := max R₀ R₁
  let R := R' + 1
  let B := C * δ / r ^ 2 + 1
  have hR' : 0 ≤ R' := hR₀.trans (le_max_left _ _)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨R, by dsimp [R]; positivity, B, hB, fun s t ht hs ↦ ?_⟩
  let z : Point := (s, t)
  let S := ball z r ∩ closedStrip
  let a := if out then -R' else R'
  have hSub : S ⊆ X a ×ˢ Width := by
    intro y hy
    have hd := mem_ball.1 hy.1
    have hd' := (le_max_left _ _).trans_lt (show max (dist y.1 s) (dist y.2 t) < r from hd)
    rw [Real.dist_eq] at hd'
    refine ⟨?_, hy.2⟩
    cases out
    · change R ≤ s at hs
      change R' ≤ y.1
      dsimp only [R] at hs
      linarith [(abs_lt.1 hd').1]
    · change s ≤ -R at hs
      change y.1 ≤ -R'
      dsimp only [R] at hs
      linarith [(abs_lt.1 hd').2]
  have hmaps : MapsTo v S O := by
    intro y hy
    refine hNear y.1 y.2 hy.2 ?_
    have hY := (hSub hy).1
    cases out
    · exact (le_max_left _ _).trans hY
    · exact hY.trans (neg_le_neg (le_max_left _ _))
  have ha : if out then a ≤ -R₁ else R₁ ≤ a := by
    cases out
    · exact le_max_right _ _
    · exact neg_le_neg (le_max_right _ _)
  have hTailmeas : MeasurableSet (X a ×ˢ Width) := by
    cases out
    · exact measurableSet_Ici.prod measurableSet_Icc
    · exact measurableSet_Iic.prod measurableSet_Icc
  have hIn : X a ×ˢ Width ⊆ closedStrip := fun _ hz ↦ hz.2
  have hPos : ∀ᵐ y ∂volume.restrict (X a ×ˢ Width), 0 ≤ e y := by
    refine (ae_restrict_iff' hTailmeas).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip hIn] with y hy hY
    exact u.density_nonneg (hy hY)
  have hE : r ^ 2 + ∫ y in S, e y < δ := by
    have hh := setIntegral_mono_set (he.mono_set (prod_mono (subset_univ (X a)) le_rfl)) hPos
      (Eventually.of_forall hSub)
    linarith [hh.trans_lt (hSmall a ha)]
  have hSmeas : MeasurableSet S := measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hEn : 0 ≤ r ^ 2 + ∫ y in S, e y := by
    have hEn' : 0 ≤ ∫ y in S, e y := by
      apply setIntegral_nonneg_of_ae_restrict
      refine (ae_restrict_iff' hSmeas).2 ?_
      filter_upwards [closedStrip_ae_le_openStrip (S := S) inter_subset_right] with y hy hY
      exact u.density_nonneg (hy hY)
    positivity
  have hbound : r ^ 2 * ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ^ 2 ≤ C * δ := by
    by_cases hside : t ≤ 1 / 2
    · have hread := cobordismFixedBoundary_stripMeanValue_readback hι u false s t r
        ⟨ht.1, hside⟩ hr hr₄ (O := O₀) (L := range j₀) (Subset.rfl) (δ := δ₀) (C := C₀)
        (fun w hsm hcr htr hi hm hmn hs ↦ hSE₀ w ⟨ht.1, hside⟩ hr hr₀ hsm hcr htr hi hm hmn hs)
      have hz : ((s, (if false then 1 else 0)) : Point) + (if false then -1 else (1 : ℝ)) • ((0 : ℝ), t) = z := by
        simp [z]
      dsimp only at hread
      rw [hz] at hread
      have hh := hread (fun y hy ↦ (hmaps hy).1) (hE.trans_le (min_le_left _ _))
      exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hEn).trans
        (mul_le_mul_of_nonneg_left hE.le hC))
    · have hside' : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [le_of_not_ge hside]⟩
      have hread := cobordismFixedBoundary_stripMeanValue_readback hι u true s (1 - t) r
        hside' hr hr₄ (O := O₁) (L := range j₁) (Subset.rfl) (δ := δ₁) (C := C₁)
        (fun w hsm hcr htr hi hm hmn hs ↦ hSE₁ w hside' hr hr₁ hsm hcr htr hi hm hmn hs)
      have hz : ((s, (if true then 1 else 0)) : Point) + (if true then -1 else (1 : ℝ)) • ((0 : ℝ), 1 - t) = z := by
        ext <;> simp [z]
      dsimp only at hread
      rw [hz] at hread
      have hh := hread (fun y hy ↦ (hmaps hy).2) (hE.trans_le (min_le_right _ _))
      exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hEn).trans
        (mul_le_mul_of_nonneg_left hE.le hC))
  have hsquare : ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ^ 2 ≤ C * δ / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).2 (by simpa only [mul_comm] using hbound)
  change ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ≤ B
  dsimp only [B]
  nlinarith [sq_nonneg (‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ - 1 / 2)]

end JainFirst.Pairwise
