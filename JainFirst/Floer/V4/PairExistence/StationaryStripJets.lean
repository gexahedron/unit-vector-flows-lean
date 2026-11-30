module

public import JainFirst.NativeInterface.V2.Strips
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips

/-!
# Complex coordinates for the native strip completion

The coordinate change preserves the exact restricted Lebesgue measures. Its
map on completed strip jets reads all three components without changing norms.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

/-- Lebesgue measure restricted to the open complex strip. -/
abbrev complexStripMeasure :=
  (volume : Measure ℂ).restrict {z | (z.re, z.im) ∈ Floer.openStrip}

/-- Complex coordinates on the open real-coordinate strip preserve its measure. -/
theorem stripRealProd_measurePreserving :
    MeasurePreserving Complex.measurableEquivRealProd
      ((volume : Measure ℂ).restrict {z | (z.re, z.im) ∈ Floer.openStrip})
      (volume.restrict Floer.openStrip) :=
  Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding Floer.openStrip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {planes : Bool → ℝ → Submodule ℝ E}

local notation "W" => StripW1p δ planes p
local notation "μ" => (volume.restrict Floer.openStrip)
local notation "ν" => complexStripMeasure

/-- The literal three-component jet on the complex strip. -/
def stripComplexJets : W →L[ℝ] Lp (E × E × E) p ν :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ stripRealProd_measurePreserving).toContinuousLinearMap.comp
    (StripW1p δ planes p).subtypeL

theorem stripComplexJets_ae_eq (v : W) :
    (stripComplexJets v : ℂ → E × E × E) =ᵐ[ν] (fun z ↦ v.val (z.re, z.im)) :=
  Lp.coeFn_compMeasurePreserving v.val stripRealProd_measurePreserving

/-- The inverse of real-pair coordinates is the same complex expression used
in the native tubular realization predicate. -/
theorem complexRealProd_symm_apply (w : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm w = (w.1 : ℂ) + (w.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem stripComplexJets_raw_iff (v : W) (ξ : ℂ → E) :
    ((stripComplexJets v : ℂ → E × E × E) =ᵐ[ν]
      (fun z ↦ stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) (z.re, z.im))) ↔
    ((v.val : ℝ × ℝ → E × E × E) =ᵐ[μ]
      stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I))) := by
  let e := Complex.measurableEquivRealProd
  let jet := stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I))
  constructor
  · intro h
    have he : ((v.val : ℝ × ℝ → E × E × E) ∘ e) =ᵐ[ν] (jet ∘ e) :=
      (stripComplexJets_ae_eq v).symm.trans h
    have hreal := (stripRealProd_measurePreserving.symm e).quasiMeasurePreserving.ae_eq_comp he
    filter_upwards [hreal] with w hw
    simpa only [Function.comp_apply, e.apply_symm_apply] using hw
  · intro h
    exact (stripComplexJets_ae_eq v).trans
      (stripRealProd_measurePreserving.quasiMeasurePreserving.ae_eq_comp h)

end JainFirst.NativeInterface.V2
