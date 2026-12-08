module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryAmbientTransport
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreJet
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreSides

@[expose] public noncomputable section

open Function Set MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip
open JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 4500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "ν" => ((volume : Measure (ℝ × ℝ)).restrict openStrip)
local notation "μ" d:arg δ:arg => (originalUnarySobolevData d δ).measure
local notation "Jets" => (V × V × V)

theorem unaryAmbientJets_symm_mapsTo_core (d : PolygonDomain 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MapsTo (unaryAmbientJets (V := V) d hδ p).symm
      (polygonCore (originalUnarySobolevData d δ) d (unaryPolygonPlanes d planes) p)
      (stripCore δ planes p) := by
  intro v hv
  obtain ⟨η,hs,⟨C,hC,hCs,hηC⟩,hb,he⟩ := hv
  let ξ := unaryFieldToStrip d η
  let u := (unaryAmbientJets (V := V) d hδ p).symm v
  have hξ := unaryFieldToStrip_smooth d hs
  refine ⟨ξ,hξ,unaryFieldToStrip_support d hC hCs hηC,?_,?_⟩
  · intro s
    have hs₀ : (s, (0 : ℝ)) ∈ closedStrip := ⟨by norm_num, by norm_num⟩
    have hs₁ : (s, (1 : ℝ)) ∈ closedStrip := ⟨by norm_num, by norm_num⟩
    have h₀ := hb 1 _ (unaryFullStripChart_sides d s).1
    have h₁ := hb 0 _ (unaryFullStripChart_sides d s).2
    exact ⟨by simpa only [ξ,unaryFieldToStrip,indicator_of_mem hs₀,
        Function.comp_apply,unaryPolygonPlanes,unaryStripCoordinate_chart d hs₀,
        show decide ((1 : Fin 2) = 0) = false by decide, Prod.fst] using h₀,
      by simpa only [ξ,unaryFieldToStrip,indicator_of_mem hs₁,Function.comp_apply,
        unaryPolygonPlanes,unaryStripCoordinate_chart d hs₁,decide_true, Prod.fst] using h₁⟩
  · have hh : EqOn (η ∘ unaryFullStripChart d) ξ closedStrip :=
      fun q hq ↦ (indicator_of_mem hq _).symm
    have H := unaryAmbientJets_ae d hδ p u
    rw [show unaryAmbientJets d hδ p u = v from
      (unaryAmbientJets (V := V) d hδ p).apply_symm_apply v] at H
    have E := (unaryComplexWrite_measurePreserving d δ).quasiMeasurePreserving.ae_eq_comp he
    have H' := (unaryComplexWrite_measurePreserving d δ).quasiMeasurePreserving.ae_eq_comp H
    have hr : ∀ᵐ q ∂ν, q ∈ openStrip :=
      ae_restrict_mem ((isOpen_Ioo.preimage (continuous_snd :
        Continuous (Prod.snd : ℝ × ℝ → ℝ))).measurableSet)
    filter_upwards [E,H',hr] with q hE hH hq
    have hq' : unaryRealRead d (unaryComplexWrite d q) = q :=
      unaryRealRead_unaryComplexWrite d hq
    have hq₀ : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have hEq : unaryWeightRatio δ q • u q = unaryWeightRatio δ q • stripJet δ ξ q := by
      change v (unaryComplexWrite d q) = weightedJet _ d η (unaryComplexWrite d q) at hE
      change v (unaryComplexWrite d q) =
        unaryWeightRatio δ (unaryRealRead d (unaryComplexWrite d q)) •
          u (unaryRealRead d (unaryComplexWrite d q)) at hH
      rw [hq'] at hH
      have hWrite : unaryComplexWrite d q = unaryFullStripChart d q :=
        indicator_of_mem (show q ∈ Floer.openStrip from hq) _
      rw [← hH, hE, hWrite,
        unary_polygonJet_eq_original_stripJet d δ hs hq₀, unaryStripJet_eqOn δ hh hq₀]
    have hInv := congrArg (fun w : Jets ↦ (unaryWeightRatio δ q)⁻¹ • w) hEq
    simpa only [smul_smul, inv_mul_cancel₀ (unaryWeightRatio_pos δ q).ne', one_smul] using hInv


end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryAmbientJets_symm_mapsTo_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryAmbientJets_symm_mapsTo_core
