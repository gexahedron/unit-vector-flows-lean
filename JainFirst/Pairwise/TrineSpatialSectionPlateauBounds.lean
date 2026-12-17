module

public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-! Exact first jets and uniform symbol bounds for full-width cylindrical plateaux. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Native.Slice.Block (stripOpen_ae stripClosed_mem_nhds
  memLp_top_stripFibreJetField_of_bound stripFibreJetField uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "K" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem trineSpatial_plateauDerivOn
    (F : Point → W) (E : ℝ → W) (hE : ContDiff ℝ 1 E)
    {U : Set ℝ} (hU : IsOpen U) (hPlateau : ∀ s ∈ U, ∀ t ∈ Width, F (s,t) = E t)
    {s t : ℝ} (hs : s ∈ U) (ht : t ∈ Width) :
    fderivWithin ℝ F K (s,t) = (fderiv ℝ E t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have hn : Prod.fst ⁻¹' U ∈ 𝓝 (s,t) := (hU.preimage continuous_fst).mem_nhds hs
  have hEq : F =ᶠ[𝓝[K] (s,t)] E ∘ Prod.snd := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with z hz hzt
    exact hPlateau z.1 hz z.2 hzt
  rw [hEq.fderivWithin_eq_of_mem ht]
  exact (((hE.differentiable one_ne_zero t).hasFDerivAt.comp (s,t)
    (hasFDerivAt_snd (𝕜 := ℝ))).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip (s,t) ht)

/-- Far enough along either end the exact full closed-strip first jet is the
first jet of the transverse time path, with zero longitudinal component. -/
theorem eventually_trineSpatial_plateauDeriv
    (F : Point → W) (E : Bool → ℝ → W) (hE : ∀ out, ContDiff ℝ 1 (E out))
    (hPlateau : ∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Width, F (s,t) = E out t)
    (out : Bool) :
    ∀ᶠ s in tail out, ∀ t ∈ Width,
      F (s,t) = E out t ∧
        fderivWithin ℝ F K (s,t) = (fderiv ℝ (E out) t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  cases out
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (hPlateau false)
    filter_upwards [eventually_gt_atTop R] with s hs
    intro t ht
    exact ⟨hR s hs.le t ht, trineSpatial_plateauDerivOn F (E false) (hE false) isOpen_Ioi
      (fun r hr ↦ hR r (le_of_lt hr)) hs ht⟩
  · obtain ⟨L, hL⟩ := eventually_atBot.1 (hPlateau true)
    filter_upwards [eventually_lt_atBot L] with s hs
    intro t ht
    exact ⟨hL s hs.le t ht, trineSpatial_plateauDerivOn F (E true) (hE true) isOpen_Iio
      (fun r hr ↦ hL r (le_of_lt hr)) hs ht⟩

/-- Smoothness on the compact core plus both true transverse end paths bounds
the actual zeroth and first closed-strip slots uniformly. -/
theorem exists_trineSpatial_plateauUniformBound
    (F : Point → W) (hF : ContDiffOn ℝ 1 F K) (E : Bool → ℝ → W)
    (hE : ∀ out, ContDiff ℝ 1 (E out))
    (hPlateau : ∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Width, F (s,t) = E out t) :
    ∃ B ≥ 0, ∀ z ∈ K, ‖F z‖ + ‖fderivWithin ℝ F K z‖ ≤ B := by
  let G (z : Point) := ‖F z‖ + ‖fderivWithin ℝ F K z‖
  have hG : ContinuousOn G K := hF.continuousOn.norm.add
    (hF.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).norm
  have hTail (out : Bool) : ∃ B : ℝ, ∀ᶠ s in tail out, ∀ t ∈ Width, G (s,t) ≤ B := by
    let V (t : ℝ) := ‖E out t‖ + ‖fderiv ℝ (E out) t‖
    have hc : Continuous V := (hE out).continuous.norm.add ((hE out).continuous_fderiv one_ne_zero).norm
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Width) hc.continuousOn
    refine ⟨B, ?_⟩
    filter_upwards [eventually_trineSpatial_plateauDeriv F E hE hPlateau out] with s hs
    intro t ht
    obtain ⟨h₀,h₁⟩ := hs t ht
    change ‖F (s,t)‖ + ‖fderivWithin ℝ F K (s,t)‖ ≤ B
    rw [h₀, h₁]
    have h := hB t ht
    rw [Real.norm_of_nonneg (by dsimp only [V]; positivity)] at h
    have hcomp : ‖(fderiv ℝ (E out) t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
        ‖fderiv ℝ (E out) t‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
    exact (add_le_add (show ‖E out t‖ ≤ ‖E out t‖ from le_rfl) hcomp).trans h
  obtain ⟨BL,hL⟩ := hTail true
  obtain ⟨BR,hR⟩ := hTail false
  obtain ⟨a,ha⟩ := eventually_atBot.1 hL
  obtain ⟨b,hb⟩ := eventually_atTop.1 hR
  let C : Set Point := Icc a b ×ˢ Width
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact C).exists_bound_of_continuousOn
    (hG.mono fun _ hz ↦ hz.2)
  let N := max (max BL BR) (max B 0)
  refine ⟨N, (le_max_right B 0).trans (le_max_right _ _), ?_⟩
  rintro ⟨s,t⟩ ht
  change G (s,t) ≤ N
  by_cases hs : s ≤ a
  · exact (ha s hs t ht).trans ((le_max_left BL BR).trans (le_max_left _ _))
  by_cases hs' : b ≤ s
  · exact (hb s hs' t ht).trans ((le_max_right BL BR).trans (le_max_left _ _))
  have h := hB (s,t) ⟨⟨le_of_not_ge hs, le_of_not_ge hs'⟩, ht⟩
  rw [Real.norm_of_nonneg (by dsimp only [G]; positivity)] at h
  exact h.trans ((le_max_left B 0).trans (le_max_right _ _))

/-- The actual smooth bounded field and its first product-rule jet are
essentially bounded on the native open-strip measure. -/
theorem trineSpatial_plateau_memLp
    {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Point → V →L[ℝ] Y) (hF : ContDiffOn ℝ 1 F K)
    (E : Bool → ℝ → V →L[ℝ] Y) (hE : ∀ out, ContDiff ℝ 1 (E out))
    (hPlateau : ∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Width, F (s,t) = E out t) :
    MemLp F ∞ μ ∧ MemLp (stripFibreJetField F) ∞ μ := by
  obtain ⟨B,_,hB⟩ := exists_trineSpatial_plateauUniformBound F hF E hE hPlateau
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hs : Floer.openStrip ⊆ K := fun _ h ↦ Ioo_subset_Icc_self h
  refine ⟨memLp_top_of_bound ((hF.continuousOn.mono hs).aestronglyMeasurable ho.measurableSet)
    B ?_, memLp_top_stripFibreJetField_of_bound F (hF.mono hs) B ?_⟩
  · filter_upwards [stripOpen_ae] with z hz
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hB z (hs hz))
  · intro z hz
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact hB z (hs hz)

end JainFirst.Pairwise.TrineAmbient
