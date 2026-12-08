module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryAreaLp
public import JainFirst.Unconditional.StageCollarSobolev.UnaryWeightRatio
public import JainFirst.NativeInterface.V2.StripSpaces

/-! The exact original weighted strip source is identified with the
native punctured unary polygon source after taking the closure of the
actual curved-trace compactly supported smooth jets on each side. -/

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

/-- The polygon side preceding the input is the lower physical trace;
the side preceding the output is the upper physical trace. -/
def unaryPolygonPlanes (d : PolygonDomain 1) (planes : Bool → ℝ → Submodule ℝ V)
    (i : Fin 2) (z : ℂ) : Submodule ℝ V :=
  planes (decide (i = 0)) (unaryStripCoordinate d z).1

theorem unaryStripJet_eqOn (δ : ℝ) {ξ η : ℝ × ℝ → V}
    (h : EqOn ξ η closedStrip) : EqOn (stripJet δ ξ) (stripJet δ η) closedStrip := by
  intro p hp
  unfold stripJet
  rw [h hp, fderivWithin_congr h (h hp)]

theorem unaryPolygonJet_eqOn (d : PolygonDomain 1) (δ : ℝ)
    {ξ η : ℂ → V} (h : EqOn ξ η d.surface) :
    EqOn (weightedJet (originalUnarySobolevData d δ) d ξ)
      (weightedJet (originalUnarySobolevData d δ) d η) d.surface := by
  intro p hp
  unfold weightedJet
  rw [h hp, fderivWithin_congr h (h hp)]

def unaryAmbientJets (d : PolygonDomain 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp Jets p ν ≃L[ℝ] Lp Jets p (μ d δ) :=
  (unaryWeightRatioLpEquiv hδ p).trans (unaryAreaLpIsometry d δ p).toContinuousLinearEquiv

theorem unaryAmbientJets_ae (d : PolygonDomain 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp Jets p ν) :
    unaryAmbientJets d hδ p u =ᵐ[μ d δ]
      fun z ↦ unaryWeightRatio δ (unaryRealRead d z) • u (unaryRealRead d z) := by
  have ha := unaryAreaLpIsometry_ae d δ p (unaryWeightRatioLpEquiv hδ p u)
  have h := (unaryRealRead_measurePreserving d δ).quasiMeasurePreserving.ae_eq_comp
    (unaryWeightRatioLpEquiv_ae hδ p u)
  exact ha.trans h


end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryAmbientJets_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryAmbientJets_ae
