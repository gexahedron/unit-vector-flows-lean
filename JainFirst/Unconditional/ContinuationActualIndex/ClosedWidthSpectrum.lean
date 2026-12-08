module

public import JainFirst.GluingSpliceSpectral
import all JainFirst.GluingSpliceSpectral
import all TauCeti.Analysis.ODE.DysonSeries

/-! The original signed spectral equation is posed on the closed
transverse chord. The propagator and spectrum do not depend on an
extension of its coefficient outside that width. -/

@[expose] public noncomputable section

open Set TauCeti

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

local notation "Width" => Icc (0 : ℝ) 1

private theorem dysonSeries_eqOn_width
    {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {p q : ℝ → B} (h : EqOn p q Width) :
    EqOn (dysonSeries p) (dysonSeries q) Width := by
  have hTerm (n : ℕ) : EqOn (dysonTerm p n) (dysonTerm q n) Width := by
    induction n with
    | zero =>
        intro t _
        rw [dysonTerm_zero,dysonTerm_zero]
    | succ n ih =>
        intro t ht
        rw [dysonTerm_succ,dysonTerm_succ]
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ht.1] at hr
        have hw : r ∈ Width := ⟨hr.1,hr.2.trans ht.2⟩
        change dysonTerm p n r * p r = dysonTerm q n r * q r
        rw [ih hw,h hw]
  intro t ht
  unfold dysonSeries
  exact tsum_congr fun n ↦ hTerm n ht

/-- Equality on the whole closed chord interval suffices for equal
literal left propagators throughout that interval. -/
theorem dysonSeriesLeft_eqOn_closedChordWidth
    {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {p q : ℝ → B} (h : EqOn p q Width) :
    EqOn (dysonSeriesLeft p) (dysonSeriesLeft q) Width := by
  have hOp : EqOn (fun t ↦ MulOpposite.op (p t)) (fun t ↦ MulOpposite.op (q t)) Width :=
    fun t ht ↦ congrArg MulOpposite.op (h ht)
  intro t ht
  unfold dysonSeriesLeft
  exact congrArg MulOpposite.unop (dysonSeries_eqOn_width hOp ht)

/-- Replacing only the coefficient beyond the original closed width
preserves the exact same signed chord spectral test. -/
theorem transverseChordPlanes_iff_of_eqOn_closedChordWidth
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p q : ℝ → V →L[ℝ] V} (h : EqOn p q Width)
    (L₀ L₁ : Submodule ℝ V) :
    TransverseChordPlanes p L₀ L₁ ↔ TransverseChordPlanes q L₀ L₁ := by
  unfold TransverseChordPlanes
  rw [dysonSeriesLeft_eqOn_closedChordWidth h (show (1 : ℝ) ∈ Width from ⟨zero_le_one,le_rfl⟩)]

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.dysonSeriesLeft_eqOn_closedChordWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.dysonSeriesLeft_eqOn_closedChordWidth

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.transverseChordPlanes_iff_of_eqOn_closedChordWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.transverseChordPlanes_iff_of_eqOn_closedChordWidth
