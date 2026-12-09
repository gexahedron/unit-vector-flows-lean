module

public import JainFirst.Floer.V3.Cards.NormalizationLifts
public import JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all Mathlib.Algebra.Homology.ComplexShape
import all TauCeti.Topology.Category.TopPair

/-!
# Transport to the critical lift using the actual universal winding

The winding character vanishes on absolute classes. Adding its roots-valued character
to a reference relative evaluation therefore keeps the same absolute cohomology class.
The relative Kronecker equivalence realizes the transported character, without a choice
of orientation for the relative connecting map.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype E] (G : Graph V E)

local notation "Pₜ" =>
  TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E))

/-- The reference evaluation plus the roots-valued actual universal-disc winding. -/
def normalizationCriticalCharacter (q roots : Dart E → Kˣ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ)) (βU : Lift Pₜ (twistingClass q)) :
    ↥((Pₜ).singularHomology Zₘ 2) →ₗ[ℤ] Additive Kˣ := by
  let f : ↥((Pₜ).singularHomology Zₘ 2) →+ Additive Kˣ :=
    { toFun := fun B ↦ βU.evaluate B + ∑ i,
        ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
          (V2.decoratedLabels G) none).hom B) i • Additive.ofMul (roots i)
      map_zero' := by
        simp only [map_zero, zero_add]
        simp
      map_add' := fun B C ↦ by
        simp only [map_add, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
        abel }
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n B ↦ by
        rw [RingHom.id_apply]
        exact (congrArg f (int_smul_eq_zsmul _ n B)).trans
          ((f.map_zsmul n B).trans (int_smul_eq_zsmul _ n (f B)).symm) }

variable (q roots : Dart E → Kˣ)
  (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    (Dart E → ℤ))
  (ω : ∀ _i : Dart E,
    (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of (cliffordTorus (Dart E)))) Zₘ).X 1 ⟶ Zₘ)
  (hν : UniversalBoundaryWinding G ν ω)

include hν in
private theorem criticalCharacter_absolute
    (βU : Lift Pₜ (twistingClass q))
    (B : IntegralSecondHomology (Dart E → UnitSphere)) :
    normalizationCriticalCharacter G q roots ν βU ((Pₜ).singularHomologyπ Zₘ 2 B) =
      ((TopCat.of (Dart E → UnitSphere)).singularKronecker ℤ 2 (twistingClass q)).hom B := by
  have h := ConcreteCategory.congr_hom
    (polygonClass_disc_absolute (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none) B
  simp only [ConcreteCategory.comp_apply] at h
  have h' : (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none).hom ((Pₜ).singularHomologyπ Zₘ 2 B) =
      PolygonClass.absolute (X := TopCat.of (Dart E → UnitSphere))
        (V2.decoratedLabels G) B := h
  have hz := universalBoundaryWinding_absolute G hν B
  unfold normalizationCriticalCharacter
  change βU.evaluate ((Pₜ).singularHomologyπ Zₘ 2 B) +
    ∑ i, ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none).hom ((Pₜ).singularHomologyπ Zₘ 2 B)) i •
        Additive.ofMul (roots i) = _
  rw [βU.evaluate_absolute]
  erw [h', hz]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

/-- The transported lift keeps the given absolute background. -/
def normalizationCriticalLift
    (βU : Lift Pₜ (twistingClass q)) : Lift Pₜ (twistingClass q) :=
  normalizationLiftOfCharacter (Pₜ) (twistingClass q)
    (normalizationCriticalCharacter G q roots ν βU)
    (criticalCharacter_absolute G q roots ν ω hν βU)

/-- The frozen critical-lift equation holds on every actual torus relative class. -/
theorem CriticalLiftNormalization_holds (βU : Lift Pₜ (twistingClass q)) :
    CriticalLiftNormalization G q roots ν
      (normalizationCriticalLift G q roots ν ω hν βU) βU := by
  intro B
  rw [normalizationCriticalLift, normalizationLiftOfCharacter_evaluate]
  rfl

include hν in
/-- Square roots and a compatible critical lift exist for every reference torus lift. -/
theorem normalizationCriticalLift_exists (βU : Lift Pₜ (twistingClass q)) :
    ∃ (roots : Dart E → Kˣ) (βT : Lift Pₜ (twistingClass q)),
      (∀ i, (roots i : K) ^ 2 = (q i : K)) ∧
        CriticalLiftNormalization G q roots ν βT βU := by
  obtain ⟨r, hr⟩ := exists_cliffordMonodromy q
  exact ⟨r, normalizationCriticalLift G q r ν ω hν βU, hr,
    CriticalLiftNormalization_holds G q r ν ω hν βU⟩

end JainFirst.Floer.V3
