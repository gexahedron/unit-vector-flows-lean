module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreSupport
public import JainFirst.Floer.UnaryStripBoundaryLabels
import all JainFirst.Floer.UnaryStripPerturbations

/-! Exact upper and lower boundary trace transport on the genuine unary
chart, using the original ordered sides and no renaming of a brane. -/

@[expose] public noncomputable section

open Complex Function Set
open scoped ContDiff

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

theorem unaryFullStripChart_side_iff (d : PolygonDomain 1) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) (i : Fin 2) :
    unaryFullStripChart d p ∈ d.side i ↔ p.2 = if i = 0 then 1 else 0 := by
  constructor
  · intro hm
    fin_cases i
    · have h := unaryTime_onSide_zero d hm
      change (unaryStripCoordinate d (unaryFullStripChart d p)).2 = 1 at h
      rw [unaryStripCoordinate_chart d hp] at h
      exact h
    · have h := unaryTime_onSide_one d hm
      change (unaryStripCoordinate d (unaryFullStripChart d p)).2 = 0 at h
      rw [unaryStripCoordinate_chart d hp] at h
      exact h
  · intro he
    fin_cases i
    · change p.2 = 1 at he
      change unaryFullStripChart d p ∈ d.side (0 : Fin 2)
      simpa only [← he, Prod.mk.eta] using (unaryFullStripChart_sides d p.1).2
    · change p.2 = 0 at he
      change unaryFullStripChart d p ∈ d.side (1 : Fin 2)
      simpa only [← he, Prod.mk.eta] using (unaryFullStripChart_sides d p.1).1

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryFullStripChart_side_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryFullStripChart_side_iff
