module

public import JainFirst.BarCohomologicalRealization
public import JainFirst.Floer.V3.Envelope
import all JainFirst.BarCohomologicalRealization
import all JainFirst.Floer.V3.Envelope
import all JainFirst.TwistedTransportCategory

/-!
# Intrinsic generation from finite cohomological bar corrections

A finite factorization up to a boundary gives a retract in the actual even cohomology
category with arbitrary supplied units. The Karoubi embedding gives exactly the intrinsic
split-generation statement. The general theorem explicitly assumes existence of finite
corrected bar data; this file does not construct those data in all lengths. Strict original
units discharge that premise using the existing suffix construction, independently of the
choice of units on the twisted category.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open JainFirst.AInfinityCategory.OneSidedTwistedComplex.CohomologicalBar

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace JainFirst.Floer.V3

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits) (V : (twistedCategory C).CohomologicalUnits)

/-- A unit-in-image class and finite corrected bar data give intrinsic split generation.
Existence of the displayed corrections in all finite lengths remains an explicit premise. -/
theorem torusSplitGenerates_of_unit_mem_image_of_finiteBarCorrections (A : O)
    (hUnit : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X))
    (hCorrections : ∀ (X : O) (N : ℕ) (z : TwoSidedBar.cyclesZero C X A X),
      z.val ∈ TwoSidedBar.lengthFiltration X A X N →
        ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
          ∃ (f : TwoSidedBar.closedEven C (single C X 0) T)
            (g : TwoSidedBar.closedEven C T (single C X 0)),
            TwoSidedBar.composeThrough C X X T f.val g.val -
              TwoSidedBar.evaluate C X A X z.val ∈ LinearMap.range (C.m.differential X X)) :
    TorusSplitGenerates C V A := by
  apply (torusSplitGenerates_iff_retract_twisted C V A).mpr
  intro X
  obtain ⟨z, hz⟩ := hUnit X
  obtain ⟨T, hT, i, p, hip⟩ :=
    evaluateHomology_factorsThrough_of_finiteCorrections C V A X (hCorrections X) z
  have he : i ≫ p = 𝟙 (realize C V (single C X 0)) := by
    rw [hip, hz, CohomologicalBar.originalClass_unit]
  let r : Retract (realize C V (single C X 0)) (realize C V T) := ⟨i, p, he⟩
  exact ⟨T, hT, ⟨r.map (toKaroubi _)⟩⟩

/-- With strict original units, the unit-in-image criterion works for any supplied
cohomological units on the twisted category and any original unit representatives. -/
theorem torusSplitGenerates_of_unit_mem_image_of_strictUnits
    (S : C.StrictUnits) (A : O) [∀ X, Module.Finite K (Q.hom A X)]
    (hUnit : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X)) :
    TorusSplitGenerates C V A := by
  apply (torusSplitGenerates_iff_retract_twisted C V A).mpr
  intro X
  obtain ⟨z, hz⟩ := hUnit X
  obtain ⟨T, hT, i, p, hip⟩ :=
    evaluateHomology_factorsThrough_of_strictUnits C V S A X z
  have he : i ≫ p = 𝟙 (realize C V (single C X 0)) := by
    rw [hip, hz, CohomologicalBar.originalClass_unit]
  let r : Retract (realize C V (single C X 0)) (realize C V T) := ⟨i, p, he⟩
  exact ⟨T, hT, ⟨r.map (toKaroubi _)⟩⟩

end JainFirst.Floer.V3
