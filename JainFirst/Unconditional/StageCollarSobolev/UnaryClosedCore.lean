module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryAmbientTransport
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreForward
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreReverse
public import JainFirst.Unconditional.StageCollarSobolev.ClosedJetTransport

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

/-- The selected source norm is transported on the exact closed spans
of literal raw jets, with reciprocal Lp chart and paired boundary labels. -/
def unarySobolevSourceEquiv (d : PolygonDomain 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ planes p ≃L[ℝ]
      PolygonW1p (originalUnarySobolevData d δ) d (unaryPolygonPlanes d planes) p := by
  let e : Lp Jets p ν ≃L[ℝ] Lp Jets p (μ d δ) := unaryAmbientJets d hδ p
  let A : Set (Lp Jets p ν) := stripCore δ planes p
  let B : Set (Lp Jets p (μ d δ)) :=
    polygonCore (originalUnarySobolevData d δ) d (unaryPolygonPlanes d planes) p
  have hAB : MapsTo e A B := unaryAmbientJets_mapsTo_core d hδ planes p
  have hBA : MapsTo e.symm B A := unaryAmbientJets_symm_mapsTo_core d hδ planes p
  unfold StripW1p PolygonW1p
  exact closedJetSpanEquiv (X := Lp Jets p ν) (Y := Lp Jets p (μ d δ))
    e (A := A) (B := B) hAB hBA


end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unarySobolevSourceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unarySobolevSourceEquiv
