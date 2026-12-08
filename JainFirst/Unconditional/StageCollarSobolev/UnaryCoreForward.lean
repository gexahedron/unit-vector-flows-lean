module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryAmbientTransport
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreJet
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreSides
public import JainFirst.Floer.V4.Cards.NodesDomains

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

theorem unaryAmbientJets_mapsTo_core (d : PolygonDomain 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MapsTo (unaryAmbientJets (V := V) d hδ p) (stripCore δ planes p)
      (polygonCore (originalUnarySobolevData d δ) d (unaryPolygonPlanes d planes) p) := by
  intro u hu
  obtain ⟨ξ,hs,hc,hb,he⟩ := hu
  let η := unaryFieldToPolygon d ξ
  have hη := unaryFieldToPolygon_smooth d hs
  refine ⟨η,hη,unaryFieldToPolygon_support d hc,?_,?_⟩
  · intro i z hz
    obtain ⟨q,hq,rfl⟩ :=
      (unaryFullStripChart_bijOn d).surjOn (d.side_subset_surface i hz)
    have hside := (unaryFullStripChart_side_iff d hq i).mp hz
    have hmem := (unaryFullStripChart_bijOn d).mapsTo hq
    unfold unaryPolygonPlanes
    rw [unaryStripCoordinate_chart d hq]
    change unaryFieldToPolygon d ξ (unaryFullStripChart d q) ∈ _
    rw [unaryFieldToPolygon, indicator_of_mem hmem, Function.comp_apply,
      unaryStripCoordinate_chart d hq]
    fin_cases i
    · change q.2 = 1 at hside
      rw [show q = (q.1,1) from Prod.ext rfl hside]
      exact (hb q.1).2
    · change q.2 = 0 at hside
      rw [show q = (q.1,0) from Prod.ext rfl hside]
      exact (hb q.1).1
  · have hh : EqOn (η ∘ unaryFullStripChart d) ξ closedStrip := by
      intro q hq
      have hmem := (unaryFullStripChart_bijOn d).mapsTo hq
      simp only [η,Function.comp_apply,unaryFieldToPolygon,indicator_of_mem hmem,
        unaryStripCoordinate_chart d hq]
    have h := unaryAmbientJets_ae d hδ p u
    have he' := (unaryRealRead_measurePreserving d δ).quasiMeasurePreserving.ae_eq_comp he
    have hr : ∀ᵐ z ∂(μ d δ), z ∈ openDisc := ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [h,he',hr] with z h₁ h₂ hz
    obtain ⟨q,hq,rfl⟩ := (unaryFullStripChart_bijOn_open d).surjOn hz
    have hs' : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have hq' := unaryRealRead_unaryComplexWrite d hq
    rw [unaryComplexWrite, indicator_of_mem hq] at hq'
    change (u : ℝ × ℝ → Jets) (unaryRealRead d (unaryFullStripChart d q)) =
      stripJet δ ξ (unaryRealRead d (unaryFullStripChart d q)) at h₂
    rw [h₁, h₂, hq', unary_polygonJet_eq_original_stripJet d δ hη hs',
      unaryStripJet_eqOn δ hh hs']



end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryAmbientJets_mapsTo_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryAmbientJets_mapsTo_core
