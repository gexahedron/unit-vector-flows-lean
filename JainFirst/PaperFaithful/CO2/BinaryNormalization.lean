module

public import JainFirst.StrictifyUnitSplitting
public import JainFirst.ParityUnitActionHomotopy
public import Mathlib.LinearAlgebra.BilinearMap
import all JainFirst.StrictifyUnitSplitting
import all JainFirst.ParityUnitActionHomotopy

/-!
# The initial binary normalization in Seidel's strictification

A scalar chain retraction of the chosen unit and the existing odd unit-action
homotopies construct a binary operation with exact unit laws. Its difference from
the old binary operation is an explicit bilinear chain homotopy. This is the
initial binary step, not an assertion of the higher-arity strictification theorem.
-/

public noncomputable section

open LinearMap

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

section Linear

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
  (d : Module.End k M) (mu : M →ₗ[k] M →ₗ[k] M) (e : M)
  (alpha : Module.Dual k M)

/-- A bilinear scalar corner with a prescribed value. -/
def scalarCorner (c : M) : M →ₗ[k] M →ₗ[k] M :=
  ((LinearMap.mul k k).compl₁₂ alpha alpha).compr₂
    ((LinearMap.id : k →ₗ[k] k).smulRight c)

private theorem scalarCorner_apply (c a b : M) :
    scalarCorner alpha c a b = (alpha a * alpha b) • c := by
  simp [scalarCorner]

/-- Normalize both unit slots while retaining the old product on the unit complement. -/
def normalizedBinary : M →ₗ[k] M →ₗ[k] M :=
  mu + alpha.smulRight (LinearMap.id - mu e) +
    (alpha.smulRight (LinearMap.id - mu.flip e)).flip -
      scalarCorner alpha (e - mu e e)

private theorem normalizedBinary_apply (a b : M) :
    normalizedBinary mu e alpha a b = mu a b + alpha a • (b - mu e b) +
      alpha b • (a - mu a e) - (alpha a * alpha b) • (e - mu e e) := by
  simp [normalizedBinary, scalarCorner_apply]

/-- The normalized binary operation has the exact left unit law. -/
theorem normalizedBinary_left (ha : alpha e = 1) (b : M) :
    normalizedBinary mu e alpha e b = b := by
  rw [normalizedBinary_apply, ha, one_smul, one_mul]
  abel

/-- The normalized binary operation has the exact right unit law. -/
theorem normalizedBinary_right (ha : alpha e = 1) (a : M) :
    normalizedBinary mu e alpha a e = a := by
  rw [normalizedBinary_apply, ha, one_smul, mul_one]
  abel

/-- The explicit binary coordinate correction, in terms of the two unit-action homotopies. -/
def binaryNormalizationHomotopy (left right : Module.End k M) : M →ₗ[k] M →ₗ[k] M :=
  alpha.smulRight left + (alpha.smulRight right).flip - scalarCorner alpha (left e)

private theorem binaryNormalizationHomotopy_apply (left right : Module.End k M) (a b : M) :
    binaryNormalizationHomotopy e alpha left right a b =
      alpha a • left b + alpha b • right a - (alpha a * alpha b) • left e := by
  simp [binaryNormalizationHomotopy, scalarCorner_apply]

/-- The binary correction gives the full all-cochain homotopy equation. -/
theorem binaryNormalizationHomotopy_equation
    (he : d e = 0) (halpha : alpha ∘ₗ d = 0) (left right : Module.End k M)
    (hleft : ∀ a, d (left a) + left (d a) = a - mu e a)
    (hright : ∀ a, d (right a) + right (d a) = a - mu a e) (a b : M) :
    d (binaryNormalizationHomotopy e alpha left right a b) +
      binaryNormalizationHomotopy e alpha left right (d a) b +
      binaryNormalizationHomotopy e alpha left right a (d b) =
        normalizedBinary mu e alpha a b - mu a b := by
  have hz (a : M) : alpha (d a) = 0 := LinearMap.congr_fun halpha a
  have hle : d (left e) = e - mu e e := by
    simpa only [he, map_zero, add_zero] using hleft e
  simp only [binaryNormalizationHomotopy_apply, map_add, map_sub, map_smul, hz,
    zero_smul, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  calc
    _ = alpha a • (d (left b) + left (d b)) +
        alpha b • (d (right a) + right (d a)) -
          (alpha a * alpha b) • d (left e) := by
      simp only [smul_add]
      abel
    _ = normalizedBinary mu e alpha a b - mu a b := by
      rw [hleft, hright, hle, normalizedBinary_apply]
      abel

end Linear

section Category

universe u v w

variable {k : Type w} [Field k] [CharP k 2] {O : Type u}
  {Q : JainFirst.ParityLinearQuiver.{u, v, w} k O}
  (C : JainFirst.AInfinityCategory Q) (U : C.CohomologicalUnits)
  (X : O) (hne : C.cohomologyClass X X (U.cycle X) ≠ 0)

/-- The explicit normalized endomorphism product at an object with nonzero unit class. -/
def normalizedEndProduct : Q.hom X X →ₗ[k] Q.hom X X →ₗ[k] Q.hom X X :=
  normalizedBinary (C.m.comp X X X) (U.cycle X)
    (JainFirst.AInfinityCategory.Strictify.unitChainRetraction C U X hne)

/-- The constructed product has both exact unit laws, with the original unit cochain. -/
theorem normalizedEndProduct_units (a : Q.hom X X) :
    normalizedEndProduct C U X hne (U.cycle X) a = a ∧
      normalizedEndProduct C U X hne a (U.cycle X) = a := by
  have ha := JainFirst.AInfinityCategory.Strictify.unitChainRetraction_unit C U X hne
  exact ⟨normalizedBinary_left _ _ _ ha a, normalizedBinary_right _ _ _ ha a⟩

/-- The new product agrees with the old product on cohomology, via the explicit
binary coordinate correction. No geometric chain-unit premise is used. -/
theorem normalizedEndProduct_sub_mem_range (a b : C.Cycles X X) :
    normalizedEndProduct C U X hne a b - C.m.comp X X X a b ∈
      LinearMap.range (C.m.differential X X) := by
  let alpha := JainFirst.AInfinityCategory.Strictify.unitChainRetraction C U X hne
  refine ⟨binaryNormalizationHomotopy (U.cycle X).val alpha
    (C.leftUnitHomotopy U X X) (C.rightUnitHomotopy U X X) a b, ?_⟩
  have h := binaryNormalizationHomotopy_equation (C.m.differential X X)
    (C.m.comp X X X) (U.cycle X).val alpha
    (LinearMap.mem_ker.mp (U.cycle X).property)
    (JainFirst.AInfinityCategory.Strictify.unitChainRetraction_differential C U X hne)
    (C.leftUnitHomotopy U X X) (C.rightUnitHomotopy U X X)
    (C.leftUnitHomotopy_equation U X X) (C.rightUnitHomotopy_equation U X X) a b
  simpa only [normalizedEndProduct, alpha,
    LinearMap.mem_ker.mp a.property, LinearMap.mem_ker.mp b.property,
    map_zero, LinearMap.zero_apply, add_zero] using h

end Category

end JainFirst.PaperFaithful.CO2
