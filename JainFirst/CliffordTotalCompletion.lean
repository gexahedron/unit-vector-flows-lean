module

public import JainFirst.CliffordSmithBridge
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import all JainFirst.Floer.CliffordCompletion
import all JainFirst.CliffordSmithBridge

/-!
# From periodic Clifford cohomology to its total differential module

The total module of a two-periodic complex is the product of its two terms, with the
off-diagonal differential. Its square-zero homology is canonically the product of the
two categorical cohomology groups. These statements hold for every complex of modules.

For a Laurent torus complex with a supplied Jacobian identification and vanishing odd
cohomology, we construct the completed total target and prove its normalized length-zero
formula. Thus passage from periodic cohomology to the total differential module introduces
no new normalization hypothesis. The geometric identification, odd vanishing, algebra law,
and divisor normalization are still explicit inputs.
-/

public noncomputable section

open CategoryTheory LinearMap JainFirst.EquatorJacobian JainFirst.Floer
open scoped TensorProduct

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

section Total

variable {A : Type} [CommRing A]

/-- The underlying total module of a two-periodic cochain complex. -/
abbrev PeriodicTotal (C : CochainComplex (ModuleCat A) (ZMod 2)) := C.X 0 × C.X 1

/-- Forget parity by using the off-diagonal differential on the product of both terms. -/
@[expose] def periodicTotalDifferential (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    Module.End A (PeriodicTotal C) :=
  ((C.d 1 0).hom ∘ₗ LinearMap.snd A _ _).prod
    ((C.d 0 1).hom ∘ₗ LinearMap.fst A _ _)

/-- The actual off-diagonal total differential squares to zero. -/
theorem periodicTotalDifferential_sq (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    periodicTotalDifferential C ∘ₗ periodicTotalDifferential C = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · exact congrArg (fun f : C.X 0 ⟶ C.X 0 ↦ f x.1) (C.d_comp_d 0 1 0)
  · exact congrArg (fun f : C.X 1 ⟶ C.X 1 ↦ f x.2) (C.d_comp_d 1 0 1)

/-- The successor of the even degree is the odd degree. -/
theorem periodicNextZero : (ComplexShape.up (ZMod 2)).next 0 = 1 :=
  (ComplexShape.up _).next_eq' (ComplexShape.up_mk 0 1 (by decide))

/-- The successor of the odd degree is the even degree. -/
theorem periodicNextOne : (ComplexShape.up (ZMod 2)).next 1 = 0 :=
  (ComplexShape.up _).next_eq' (ComplexShape.up_mk 1 0 (by decide))

private theorem prev_zero : (ComplexShape.up (ZMod 2)).prev 0 = 1 :=
  (ComplexShape.up _).prev_eq' (ComplexShape.up_mk 1 0 (by decide))

private theorem prev_one : (ComplexShape.up (ZMod 2)).prev 1 = 0 :=
  (ComplexShape.up _).prev_eq' (ComplexShape.up_mk 0 1 (by decide))

/-- The even component of a total cycle is a cycle in the periodic complex. -/
def periodicTotalEvenCycle (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    ker (periodicTotalDifferential C) →ₗ[A] ker (C.d 0 1).hom :=
  ((LinearMap.fst A _ _) ∘ₗ (ker (periodicTotalDifferential C)).subtype).codRestrict _
    fun z ↦ congrArg Prod.snd (LinearMap.mem_ker.mp z.property)

/-- The odd component of a total cycle is a cycle in the periodic complex. -/
def periodicTotalOddCycle (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    ker (periodicTotalDifferential C) →ₗ[A] ker (C.d 1 0).hom :=
  ((LinearMap.snd A _ _) ∘ₗ (ker (periodicTotalDifferential C)).subtype).codRestrict _
    fun z ↦ congrArg Prod.fst (LinearMap.mem_ker.mp z.property)

private def totalCycleClasses (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    ker (periodicTotalDifferential C) →ₗ[A] C.homology 0 × C.homology 1 :=
  ((C.moduleCatKerHomologyClass periodicNextZero) ∘ₗ periodicTotalEvenCycle C).prod
    ((C.moduleCatKerHomologyClass periodicNextOne) ∘ₗ periodicTotalOddCycle C)

private theorem totalCycleClasses_surjective
    (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    Function.Surjective (totalCycleClasses C) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := C.moduleCatKerHomologyClass_surjective periodicNextZero x
  obtain ⟨b, hb⟩ := C.moduleCatKerHomologyClass_surjective periodicNextOne y
  have hz : (a.val, b.val) ∈ ker (periodicTotalDifferential C) := by
    exact Prod.ext (LinearMap.mem_ker.mp b.property) (LinearMap.mem_ker.mp a.property)
  exact ⟨⟨(a.val, b.val), hz⟩, Prod.ext ha hb⟩

private theorem totalCycleClasses_ker (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    ker (totalCycleClasses C) = (periodicTotalDifferential C).boundariesInKer := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_boundariesInKer]
  change (C.moduleCatKerHomologyClass periodicNextZero (periodicTotalEvenCycle C z),
    C.moduleCatKerHomologyClass periodicNextOne (periodicTotalOddCycle C z)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, C.moduleCatKerHomologyClass_eq_moduleCatHomologyClass,
    C.moduleCatKerHomologyClass_eq_moduleCatHomologyClass,
    C.moduleCatHomologyClass_eq_zero_iff _ _ _ prev_zero,
    C.moduleCatHomologyClass_eq_zero_iff _ _ _ prev_one]
  constructor
  · rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    exact ⟨(a, b), Prod.ext hb ha⟩
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨⟨b, congrArg Prod.fst h⟩, ⟨a, congrArg Prod.snd h⟩⟩

/-- The homology of the actual total differential is both parity cohomology groups.
This uses the categorical homology of the supplied complex, not a replacement complex. -/
def periodicTotalHomologyEquiv (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    (periodicTotalDifferential C).homology (periodicTotalDifferential_sq C) ≃ₗ[A]
      C.homology 0 × C.homology 1 :=
  (Submodule.quotEquivOfEq _ _ (totalCycleClasses_ker C).symm).trans
    ((totalCycleClasses C).quotKerEquivOfSurjective (totalCycleClasses_surjective C))

/-- The total homology comparison reads the two components of a cycle. -/
theorem periodicTotalHomologyEquiv_class (C : CochainComplex (ModuleCat A) (ZMod 2))
    (z : ker (periodicTotalDifferential C)) :
    periodicTotalHomologyEquiv C
        ((periodicTotalDifferential C).homologyπ (periodicTotalDifferential_sq C) z) =
      (C.moduleCatKerHomologyClass periodicNextZero (periodicTotalEvenCycle C z),
        C.moduleCatKerHomologyClass periodicNextOne (periodicTotalOddCycle C z)) := by
  simp [periodicTotalHomologyEquiv, LinearMap.homologyπ_apply,
    Submodule.quotEquivOfEq_mk, totalCycleClasses]

/-- Include even cohomology in the actual total homology. -/
@[expose] def periodicEvenToTotal (C : CochainComplex (ModuleCat A) (ZMod 2)) :
    C.homology 0 →ₗ[A]
      (periodicTotalDifferential C).homology (periodicTotalDifferential_sq C) :=
  (periodicTotalHomologyEquiv C).symm.toLinearMap ∘ₗ LinearMap.inl A _ _

/-- Including an even cycle sends it to the class of that cycle with zero odd component. -/
theorem periodicEvenToTotal_class (C : CochainComplex (ModuleCat A) (ZMod 2))
    (z : ker (C.d 0 1).hom) :
    periodicEvenToTotal C (C.moduleCatKerHomologyClass periodicNextZero z) =
      (periodicTotalDifferential C).homologyπ (periodicTotalDifferential_sq C)
        ⟨(z.val, 0), by
          exact Prod.ext (map_zero (C.d 1 0).hom) (LinearMap.mem_ker.mp z.property)⟩ := by
  apply (periodicTotalHomologyEquiv C).injective
  rw [periodicTotalHomologyEquiv_class]
  change periodicTotalHomologyEquiv C
      ((periodicTotalHomologyEquiv C).symm (_, 0)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact Prod.ext rfl (map_zero _).symm

end Total

section Completion

variable {K ι : Type} [Field K] [Fintype ι] [CharP K 2]

local notation "S" => Laurent ι K
/-- The actual periodic extension of coefficients of the supplied Laurent complex. -/
abbrev completedTorusComplex (roots : ι → Kˣ) (C : LaurentTorusComplex ι K) :=
  (periodicBaseChange S (Completion roots)).obj C

/-- Restrict the Laurent module structure in exported cohomology-map types to K. -/
local instance (M : ModuleCat S) : Module K M :=
  Module.compHom M (algebraMap K S)

/-- The restricted ground-field action agrees with the Laurent scalar action. -/
local instance (M : ModuleCat S) : IsScalarTower K S M :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Restrict completed module structures in exported map types to the ground field. -/
local instance (roots : ι → Kˣ) (M : ModuleCat (Completion roots)) : Module K M :=
  Module.compHom M (algebraMap K (Completion roots))

/-- The restricted ground-field action agrees with the completed scalar action. -/
local instance (roots : ι → Kˣ) (M : ModuleCat (Completion roots)) :
    IsScalarTower K (Completion roots) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

omit [CharP K 2] in
/-- Flat completion preserves vanishing of odd cohomology of the supplied complex. -/
theorem completed_odd_subsingleton (roots : ι → Kˣ) (C : LaurentTorusComplex ι K)
    (hOdd : Subsingleton (C.homology 1)) :
    Subsingleton ((completedTorusComplex roots C).homology 1) := by
  let := hOdd
  exact (completedPeriodicCohomologyIso roots C 1).toLinearEquiv.symm.injective.subsingleton

/-- The completed total homology is the completed Jacobian, using the actual periodic
base change and its two cohomology groups. The geometric inputs are explicit arguments. -/
def completedTotalIdentification (roots : ι → Kˣ) (C : LaurentTorusComplex ι K)
    {q : ι → K} (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1)) :
    (periodicTotalDifferential (completedTorusComplex roots C)).homology
        (periodicTotalDifferential_sq (completedTorusComplex roots C)) ≃ₗ[Completion roots]
      CompletedJacobian roots q := by
  let := completed_odd_subsingleton roots C hOdd
  let : Unique ((completedTorusComplex roots C).homology 1) :=
    ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact periodicTotalHomologyEquiv (completedTorusComplex roots C) ≪≫ₗ LinearEquiv.prodUnique ≪≫ₗ
    completedEvenIdentification roots C identify

omit [CharP K 2] in
/-- The total identification on an even class is the existing flat-base-change one. -/
theorem completedTotalIdentification_evenToTotal (roots : ι → Kˣ)
    (C : LaurentTorusComplex ι K) {q : ι → K}
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1)) (a : (completedTorusComplex roots C).homology 0) :
    completedTotalIdentification roots C identify hOdd
        (periodicEvenToTotal (completedTorusComplex roots C) a) =
      completedEvenIdentification roots C identify a := by
  simp [completedTotalIdentification, periodicEvenToTotal, LinearEquiv.prodUnique]

/-- The actual scalar-extension map followed by inclusion of even classes in total
cohomology. It retains linearity over the ground field used in the Smith square. -/
def completedTotalClosedOpen (roots : ι → Kˣ) (C : LaurentTorusComplex ι K)
    {Q : Type} [AddCommGroup Q] [Module K Q] (co : Q →ₗ[K] C.homology 0) :
    Q →ₗ[K] (periodicTotalDifferential (completedTorusComplex roots C)).homology
      (periodicTotalDifferential_sq (completedTorusComplex roots C)) :=
  (periodicEvenToTotal (completedTorusComplex roots C)).restrictScalars K ∘ₗ
    (completedPeriodicCohomologyIso roots C 0).toLinearEquiv.toLinearMap.restrictScalars K ∘ₗ
      (TensorProduct.mk S (Completion roots) (C.homology 0) 1).restrictScalars K ∘ₗ co

omit [CharP K 2] in
/-- On each input the total closed-open map is the even inclusion of the existing
`completedClosedOpen`, whose coefficients were extended by the canonical tensor unit. -/
theorem completedTotalClosedOpen_apply (roots : ι → Kˣ) (C : LaurentTorusComplex ι K)
    {Q : Type} [AddCommGroup Q] [Module K Q] (co : Q →ₗ[K] C.homology 0) (a : Q) :
    completedTotalClosedOpen roots C co a =
      periodicEvenToTotal (completedTorusComplex roots C)
        (completedClosedOpen roots C co a) := by
  unfold completedTotalClosedOpen completedClosedOpen
  rfl

/-- The periodic normalized-map theorem transports to the actual completed total
differential module with no additional map-normalization premise. -/
theorem completedTotalIdentification_normalized (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (C : LaurentTorusComplex ι K)
    (co : SphereQuantumPresentation q →ₗ[K] C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1))
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hNorm : CliffordLengthZeroNormalization q C co identify)
    (a : SphereQuantumPresentation q) :
    completedTotalIdentification roots C identify hOdd
        (completedTotalClosedOpen roots C co a) =
      completedQuantumJacobianEquiv roots hroot a := by
  rw [completedTotalClosedOpen_apply, completedTotalIdentification_evenToTotal]
  exact completedEvenIdentification_normalized roots hroot C co identify COJac hAlg hNorm a

/-- The `hModel` equation in the total-module Smith square, with its target equivalence
constructed rather than assumed. All retained premises concern the geometric periodic map. -/
theorem completedTotalClosedOpen_eq_normalized (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (C : LaurentTorusComplex ι K)
    (co : SphereQuantumPresentation q →ₗ[K] C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1))
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hNorm : CliffordLengthZeroNormalization q C co identify) :
    completedTotalClosedOpen roots C co =
      ((completedTotalIdentification roots C identify hOdd).symm.restrictScalars K).toLinearMap
        ∘ₗ (completedQuantumJacobianEquiv roots hroot).toLinearMap := by
  apply LinearMap.ext
  intro a
  apply (completedTotalIdentification roots C identify hOdd).injective
  simpa using completedTotalIdentification_normalized roots hroot C co identify hOdd
    COJac hAlg hNorm a

/-- Transfer the constructed completed target to any supplied chain-equivalent actual
differential module. No homology identification of that module is assumed. -/
def transportedCompletedTarget (roots : ι → Kˣ) (C : LaurentTorusComplex ι K)
    {q : ι → K} (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1))
    {M : Type} [AddCommGroup M] [Module (Completion roots) M]
    (d : Module.End (Completion roots) M) (hd : d ∘ₗ d = 0)
    (E : PeriodicTotal (completedTorusComplex roots C) ≃ₗ[Completion roots] M)
    (hE : E.toLinearMap ∘ₗ periodicTotalDifferential (completedTorusComplex roots C) =
      d ∘ₗ E.toLinearMap) :
    CompletedJacobian roots q ≃ₗ[Completion roots] d.homology hd :=
  (completedTotalIdentification roots C identify hOdd).symm ≪≫ₗ
    E.homologyEquiv (periodicTotalDifferential_sq (completedTorusComplex roots C)) hd hE

/-- The actual total `hModel` follows from a chain equivalence and compatibility with
the even inclusion of the canonical scalar-extension map. These are precise transport
premises, rather than an assumed equality with the normalized quantum-Jacobian map. -/
theorem actualCompletedTotalClosedOpen_eq_normalized (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (C : LaurentTorusComplex ι K)
    (co : SphereQuantumPresentation q →ₗ[K] C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1))
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hNorm : CliffordLengthZeroNormalization q C co identify)
    {M : Type} [AddCommGroup M] [Module (Completion roots) M]
    [Module K M] [IsScalarTower K (Completion roots) M]
    (d : Module.End (Completion roots) M) (hd : d ∘ₗ d = 0)
    (E : PeriodicTotal (completedTorusComplex roots C) ≃ₗ[Completion roots] M)
    (hE : E.toLinearMap ∘ₗ periodicTotalDifferential (completedTorusComplex roots C) =
      d ∘ₗ E.toLinearMap)
    (actualCO : SphereQuantumPresentation q →ₗ[K] d.homology hd)
    (hActual : ∀ a, actualCO a =
      E.homologyEquiv (periodicTotalDifferential_sq (completedTorusComplex roots C)) hd hE
        (completedTotalClosedOpen roots C co a)) :
    actualCO = (LinearEquiv.restrictScalars K
      (transportedCompletedTarget roots C identify hOdd d hd E hE)).toLinearMap ∘ₗ
        (completedQuantumJacobianEquiv roots hroot).toLinearMap := by
  apply LinearMap.ext
  intro a
  have hc : completedTotalClosedOpen roots C co a =
      (completedTotalIdentification roots C identify hOdd).symm
        (completedQuantumJacobianEquiv roots hroot a) := by
    apply (completedTotalIdentification roots C identify hOdd).injective
    simpa using completedTotalIdentification_normalized roots hroot C co identify hOdd
      COJac hAlg hNorm a
  rw [hActual a, hc]
  rfl

end Completion

end JainFirst.CliffordClosedOpen
