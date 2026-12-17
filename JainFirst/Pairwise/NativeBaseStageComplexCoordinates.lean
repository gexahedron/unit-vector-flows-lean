module

public import JainFirst.Floer.V4.PairExistence.StationaryStripJets
import all JainFirst.Floer.V4.PairExistence.StationaryStripJets

/-! The complex native jet reader is fixed by its literal ae raw readout.
Smooth representation on the real and complex strip uses the same source
coordinate and weight, rather than a new Sobolev carrier. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.NativeBaseStage

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ K}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "X" => StripW1p δ planes p
set_option quotPrecheck false in
local notation "Surface" => {z : ℂ | (z.re,z.im) ∈ Floer.closedStrip}
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "ν" => complexStripMeasure

/-- The literal native complex-cylinder raw jet. -/
def baseComplexRawJet (δ : ℝ) (ξ : ℂ → K) (z : ℂ) : K × K × K :=
  stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) (z.re,z.im)

/-- Its literal ae readout fixes the completed complex-jet map uniquely. -/
theorem complexJets_eq_canonical (J : X →L[ℝ] Lp (K × K × K) p ν)
    (hJ : ∀ x, (J x : ℂ → K × K × K) =ᵐ[ν] fun z ↦ x.val (z.re,z.im)) :
    J = stripComplexJets := by
  ext x : 1
  apply Lp.ext
  exact (hJ x).trans (stripComplexJets_ae_eq x).symm

/-- A smooth complex field gives its SAME real strip field under the
explicit inverse of the real-product coordinate equivalence. -/
theorem complexStrip_field_real_smooth {ξ : ℂ → K}
    (hξ : ContDiffOn ℝ ∞ ξ Surface) :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) Floer.closedStrip := by
  have hmaps : MapsTo Complex.equivRealProdCLM.symm Floer.closedStrip Surface := by
    intro w hw
    change Complex.measurableEquivRealProd (Complex.measurableEquivRealProd.symm w) ∈ Floer.closedStrip
    rwa [Complex.measurableEquivRealProd.apply_symm_apply]
  have hcomp := hξ.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.contDiffOn hmaps
  convert hcomp using 1
  funext w
  exact congrArg ξ (complexRealProd_symm_apply w).symm

/-- Real and complex represented smooth coordinates are equivalent on
the identical actual weighted source completion. -/
theorem stripComplex_represented_iff_real (x : X) :
    (∃ ξ : ℂ → K, ContDiffOn ℝ ∞ ξ Surface ∧
      (stripComplexJets x : ℂ → K × K × K) =ᵐ[ν] baseComplexRawJet δ ξ) ↔
    (∃ ξ : (ℝ × ℝ) → K, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
      (x.val : (ℝ × ℝ) → K × K × K) =ᵐ[μ] stripJet δ ξ) := by
  constructor
  · rintro ⟨ξ,hξ,hr⟩
    exact ⟨fun w ↦ ξ (w.1 + w.2 * Complex.I), complexStrip_field_real_smooth hξ,
      (stripComplexJets_raw_iff x ξ).1 hr⟩
  · rintro ⟨ξ,hξ,hr⟩
    let ξc := ξ ∘ Complex.equivRealProdCLM
    have hξc : ContDiffOn ℝ ∞ ξc Surface :=
      hξ.comp Complex.equivRealProdCLM.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
    refine ⟨ξc,hξc,(stripComplexJets_raw_iff x ξc).2 ?_⟩
    have he : (fun w : ℝ × ℝ ↦ ξc (w.1 + w.2 * Complex.I)) = ξ := by
      funext w
      rw [← complexRealProd_symm_apply w]
      exact congrArg ξ (Complex.measurableEquivRealProd.apply_symm_apply w)
    simpa only [he] using hr

end JainFirst.Pairwise.NativeBaseStage
