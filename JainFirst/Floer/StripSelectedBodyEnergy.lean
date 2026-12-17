module

public import JainFirst.NativeStripProfileCore
public import JainFirst.StripCompactnessEnergy
public import JainFirst.StripBubble2Separation
import all JainFirst.NativeStripProfileCore
import all JainFirst.StripBubble2Separation
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Physical partition of the original strip energy

Neither field coefficients nor a homology class are needed to identify the
measured thick bodies and thin necks. The area uses precisely the open-strip
Floer density, transported to the original closed-source boxes without
assigning mass to their shared boundary cuts.
-/

@[expose] public noncomputable section

open Complex Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "T" => Icc (0 : ℝ) 1

private theorem restrict_prod_Ioc_eq_Icc (a b : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Ioc a b ×ˢ T) =
      volume.restrict (Icc a b ×ˢ T) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc : Ioc a b =ᵐ[(volume : Measure ℝ)] Icc a b)]

private theorem restrict_prod_Ioi_eq_Ici (a : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Ioi a ×ˢ T) =
      volume.restrict (Ici a ×ˢ T) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set (Ioi_ae_eq_Ici : Ioi a =ᵐ[(volume : Measure ℝ)] Ici a)]

private theorem integral_left_strip_cut {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f ((univ : Set ℝ) ×ˢ T)) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Iic b ×ˢ T, f z) = (∫ z in Iic a ×ˢ T, f z) + ∫ z in Icc a b ×ˢ T, f z := by
  have hU : Iic a ×ˢ T ∪ Ioc a b ×ˢ T = Iic b ×ˢ T := by
    rw [← Set.union_prod, Set.Iic_union_Ioc_eq_Iic hab]
  have hd : Disjoint (Iic a ×ˢ T) (Ioc a b ×ˢ T) :=
    Set.disjoint_left.2 fun _ hz₁ hz₂ ↦ (not_lt_of_ge hz₁.1) hz₂.1.1
  rw [← restrict_prod_Ioc_eq_Icc, ← hU, setIntegral_union hd (measurableSet_Ioc.prod measurableSet_Icc)
    (hf.mono_set (prod_mono (subset_univ _) Subset.rfl))
    (hf.mono_set (prod_mono (subset_univ _) Subset.rfl))]

private theorem integral_split_strip_at {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f ((univ : Set ℝ) ×ˢ T)) (r : ℝ) :
    (∫ z in (univ : Set ℝ) ×ˢ T, f z) = (∫ z in Iic r ×ˢ T, f z) + ∫ z in Ici r ×ˢ T, f z := by
  have hU : Iic r ×ˢ T ∪ Ioi r ×ˢ T = (univ : Set ℝ) ×ˢ T := by
    rw [← Set.union_prod, Set.Iic_union_Ioi]
  have hd : Disjoint (Iic r ×ˢ T) (Ioi r ×ˢ T) :=
    Set.disjoint_left.2 fun _ hz₁ hz₂ ↦ ((show _ ≤ r from hz₁.1).not_gt) (show r < _ from hz₂.1)
  rw [← restrict_prod_Ioi_eq_Ici, ← hU, setIntegral_union hd (measurableSet_Ioi.prod measurableSet_Icc)
    (hf.mono_set (prod_mono (subset_univ _) Subset.rfl))
    (hf.mono_set (prod_mono (subset_univ _) Subset.rfl))]

/-- The actual closed-source measure has no mass at the common cuts. -/
theorem integral_strip_eq_seven_regions {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f ((univ : Set ℝ) ×ˢ T))
    {l a b c d r : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdr : d ≤ r) :
    (∫ z in (univ : Set ℝ) ×ˢ T, f z) =
      (∫ z in Iic l ×ˢ T, f z) + (∫ z in Icc l a ×ˢ T, f z) +
      (∫ z in Icc a b ×ˢ T, f z) + (∫ z in Icc b c ×ˢ T, f z) +
      (∫ z in Icc c d ×ˢ T, f z) + (∫ z in Icc d r ×ˢ T, f z) + ∫ z in Ici r ×ˢ T, f z := by
  rw [integral_split_strip_at hf r, integral_left_strip_cut hf hdr,
    integral_left_strip_cut hf hcd, integral_left_strip_cut hf hbc,
    integral_left_strip_cut hf hab, integral_left_strip_cut hf hla]


variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The selected original retained body without a concentration point is
exactly the usual closed rectangle around its translation center. Its mass
is the integral of the physical real-coordinate strip density there. -/
theorem Strip.mass_affine_profileCore_empty (u : Strip P input output)
    (a R r : ℝ) :
    (∫ z in affineFootprint (a : ℂ) 1 (stripProfileCore ∅ R r), u.complexDensity z) =
      ∫ z in Icc (a - R) (a + R) ×ˢ T, stripDensity P u.map z := by
  let Q := Icc (a - R) (a + R) ×ˢ T
  have hO : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hSet : affineFootprint (a : ℂ) 1 (stripProfileCore ∅ R r) =
      Complex.equivRealProdCLM ⁻¹' Q := by
    rw [affineFootprint]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hr : -R ≤ w.re ∧ w.re ≤ R := abs_le.1 hw.1.2
      have ht : w.im ∈ T := hw.1.1
      change ((a : ℂ) + (1 : ℝ) • w).re ∈ Icc (a - R) (a + R) ∧
        ((a : ℂ) + (1 : ℝ) • w).im ∈ T
      simp only [one_smul, Complex.add_re, Complex.ofReal_re, Complex.add_im,
        Complex.ofReal_im, zero_add]
      exact ⟨⟨by linarith only [hr.1], by linarith only [hr.2]⟩, ht⟩
    · intro hz
      have hR : z.re ∈ Icc (a - R) (a + R) := hz.1
      have hT : z.im ∈ T := hz.2
      refine ⟨z - (a : ℂ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change (z - (a : ℂ)).im ∈ T
        simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hT
      · change |(z - (a : ℂ)).re| ≤ R
        rw [Complex.sub_re, Complex.ofReal_re, abs_le]
        exact ⟨by linarith only [hR.1], by linarith only [hR.2]⟩
      · intro w hw
        exact (Finset.notMem_empty w hw).elim
      · change (a : ℂ) + (1 : ℝ) • (z - (a : ℂ)) = z
        rw [one_smul, add_comm, sub_add_cancel]
  have hD : u.complexDensity =
      (openStrip.indicator (stripDensity P u.map)) ∘ Complex.equivRealProdCLM := by
    funext z
    by_cases hz : Complex.equivRealProdCLM z ∈ openStrip
    · have hp : z ∈ Complex.equivRealProdCLM ⁻¹' openStrip := hz
      rw [Strip.complexDensity, indicator_of_mem hp, Function.comp_apply, indicator_of_mem hz]
    · have hp : z ∉ Complex.equivRealProdCLM ⁻¹' openStrip := hz
      rw [Strip.complexDensity, indicator_of_notMem hp, Function.comp_apply, indicator_of_notMem hz]
  have hmp : MeasurePreserving Complex.equivRealProdCLM := Complex.volume_preserving_equiv_real_prod
  rw [hSet, hD]
  simp only [Function.comp_apply]
  rw [hmp.setIntegral_preimage_emb Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding _ _,
    setIntegral_indicator hO]
  have hQO : Q ∩ openStrip = Icc (a - R) (a + R) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    constructor
    · exact fun hz ↦ ⟨hz.1.1, hz.2⟩
    · exact fun hz ↦ ⟨⟨hz.1, Ioo_subset_Icc_self hz.2⟩, hz.2⟩
  rw [hQO, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc]

/-- Exact partition of the native strip energy into two bodies, three
finite necks and the discarded tails. Shared finite cuts have measure zero. -/
theorem Strip.energy_eq_seven_regions (u : Strip P input output)
    {l a b c d r : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdr : d ≤ r) :
    u.energy =
      (∫ z in Iic l ×ˢ T, stripDensity P u.map z) + (∫ z in Icc l a ×ˢ T, stripDensity P u.map z) +
      (∫ z in Icc a b ×ˢ T, stripDensity P u.map z) + (∫ z in Icc b c ×ˢ T, stripDensity P u.map z) +
      (∫ z in Icc c d ×ˢ T, stripDensity P u.map z) + (∫ z in Icc d r ×ˢ T, stripDensity P u.map z) +
      ∫ z in Ici r ×ˢ T, stripDensity P u.map z := by
  have hi : IntegrableOn (stripDensity P u.map) ((univ : Set ℝ) ×ˢ T) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  rw [Strip.energy, restrict_openStrip_eq_closedStrip]
  exact integral_strip_eq_seven_regions hi hla hab hbc hcd hdr

end JainFirst.Floer
