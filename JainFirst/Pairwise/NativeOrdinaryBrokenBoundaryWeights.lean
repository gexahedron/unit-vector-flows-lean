module

public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamily
public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyCounts
public import JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeRestoredStageCorrectionFinite
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripQuotientClass

/-!
# Original quotient coefficients on the complete proper-stage correction family

The exact integral class of each actual retained native correction is the
sum of the classes of the two original isolated quotient points. Evaluating
that equality in the original graph character gives the product of their
weights and the exact two exponents used by the canonical native matrix.

All statements use the same common-threshold family constructed before the
coefficient field and its edge units. No class-conservation, weight-product,
finite-carrier, native-recovery or convergence premise is added. These are
coefficient readouts of actual constructed strips; identifying all ends of
a compactified moduli space with this family still requires quotient collars
and coverage. The protected base stage remains separate.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}

namespace ProperStageBrokenConfigurations

/-- The retained left representative has the integral class of the exact
original left isolated quotient point. -/
theorem leftRepresentative_polygonClass
    (b : ProperStageBrokenConfigurations G φ P) :
    b.leftRepresentative.val.polygonClass = b.2.2.2.2.1.val.polygonClass := by
  exact congrArg StripModuli.polygonClass b.leftRepresentative_point

/-- The retained right representative has the integral class of the exact
original right isolated quotient point. -/
theorem rightRepresentative_polygonClass
    (b : ProperStageBrokenConfigurations G φ P) :
    b.rightRepresentative.val.polygonClass = b.2.2.2.2.2.val.polygonClass := by
  exact congrArg StripModuli.polygonClass b.rightRepresentative_point

end ProperStageBrokenConfigurations

namespace RetainedStageCorrectionFiniteData

/-- Every actual quotient point in this retained family has exactly the
sum of the classes of its two original isolated quotient components. -/
theorem quotient_polygonClass_add
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    (A.quotient b R hR).polygonClass =
      b.2.2.2.2.1.val.polygonClass + b.2.2.2.2.2.val.polygonClass := by
  change (A.nativeStrip b R hR).polygonClass = _
  exact (A.polygonClass b R hR).trans
    (congrArg₂ (· + ·) b.leftRepresentative_polygonClass b.rightRepresentative_polygonClass)

/-- The Laurent exponent of the original corrected quotient is the sum
of the exact two isolated-strip exponents used by the native count. -/
theorem quotient_stageExponent_add
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    stageModuliExponent G φ (A.quotient b R hR) =
      stageIsolatedExponent G φ b.2.2.2.2.1 +
        stageIsolatedExponent G φ b.2.2.2.2.2 := by
  unfold stageIsolatedExponent stageModuliExponent
  rw [A.quotient_polygonClass_add b R hR, map_add]

/-- The same exponent identity holds before any field specialization,
as a Laurent-monomial product over arbitrary commutative-monoid units. -/
theorem quotient_unitMonomial_mul
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R)
    {K : Type} [CommMonoid K] (f : E → Kˣ) :
    (∏ e, f e ^ stageModuliExponent G φ (A.quotient b R hR) e) =
      (∏ e, f e ^ stageIsolatedExponent G φ b.2.2.2.2.1 e) *
        (∏ e, f e ^ stageIsolatedExponent G φ b.2.2.2.2.2 e) := by
  rw [A.quotient_stageExponent_add b R hR]
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- On every original neck past the one common threshold, the coefficient
of the same actual corrected quotient equals the product of the original
left and right quotient coefficients. No weight identity is assumed. -/
theorem quotient_stageWeight_mul
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R)
    {K : Type} [Field K] (f : E → Kˣ) :
    stageModuliWeight G φ f (A.quotient b R hR) =
      stageModuliWeight G φ f b.2.2.2.2.1.val *
        stageModuliWeight G φ f b.2.2.2.2.2.val := by
  exact A.quotient_unitMonomial_mul b R hR f

/-- The factors are literally the two coefficients in the canonical
native matrix, for any enumeration of its complete original carriers. -/
theorem quotient_canonicalStageCounts_weight_mul
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R)
    (chords : Fintype (mixedStageChord G (P.data b.1.val) b.1.val))
    (rigid : ∀ x y : mixedStageChord G (P.data b.1.val) b.1.val,
      Fintype (IsolatedStrip x y))
    {K : Type} [Field K] (f : E → Kˣ) :
    let C := canonicalStageCounts G φ b.1.val (P.data b.1.val) chords rigid
    stageModuliWeight G φ f (A.quotient b R hR) =
      stripWeight f (C.exponent b.2.2.2.2.1) *
        stripWeight f (C.exponent b.2.2.2.2.2) := by
  exact A.quotient_stageWeight_mul b R hR f

/-- Both component coefficients are those of the complete original count
constructed from this retained regular member. Neither finite carriers nor
an exponent assignment are assumptions of this formula. -/
theorem quotient_retainedRegular_properStageCounts_weight_mul
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (hRegular : RetainedRegular G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R)
    {K : Type} [Field K] (f : E → Kˣ) :
    let C := retainedRegular_properStageCounts G φ P hw hRegular b.1.val b.1.property
    stageModuliWeight G φ f (A.quotient b R hR) =
      stripWeight f (C.exponent b.2.2.2.2.1) *
        stripWeight f (C.exponent b.2.2.2.2.2) := by
  exact A.quotient_stageWeight_mul b R hR f

end RetainedStageCorrectionFiniteData

/-- The named family constructed from the same retained regular member
has the original broken-pair coefficient product at every allowed neck.
Its selection and common threshold precede the coefficient field and units. -/
theorem retainedRegular_correctionFamily_weight_mul
    (hRegular : RetainedRegular G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : (retainedRegular_correctionFamily G φ P hw hRegular).neck ≤ R)
    {K : Type} [Field K] (f : E → Kˣ) :
    stageModuliWeight G φ f
        ((retainedRegular_correctionFamily G φ P hw hRegular).quotient b R hR) =
      stageModuliWeight G φ f b.2.2.2.2.1.val *
        stageModuliWeight G φ f b.2.2.2.2.2.val :=
  (retainedRegular_correctionFamily G φ P hw hRegular).quotient_stageWeight_mul b R hR f

end JainFirst.Pairwise.NativeRestoredStage
