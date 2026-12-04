module

public import JainFirst.Pairwise.NativeHeightTorusSelected
public import JainFirst.Pairwise.NativeTorusHemisphereWeights
public import JainFirst.Pairwise.TrineHeightCriticalWeight
import all JainFirst.Pairwise.TrineHeightCriticalDiscClasses
import all JainFirst.Pairwise.NativeCoefficientAssembly

/-!
# Actual native coefficient sums on the selected height torus

The identity pair map retains the literal physical equator boundary while
restoring its existing native coefficient label.  Its effect on every
hemisphere is derived from the genuine relative pair maps.  Consequently
the existing native boundary character and common-background brane compute
the complete original Maslov-two fibre of the same selected height datum.
The two hemispheres in each factor have the same unit, so the complete sum
vanishes in characteristic two.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeHeightTorus

open JainFirst.Analysis
open Floer Floer.V4 TrineAmbient Native.Slice.Block NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxErrors 1

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "J₀" => triangleProductStructure

/-- Identity on the actual ambient and the same equator support, restoring
the boundary name used by the already constructed common coefficient. -/
def globalToNativePair :
    TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators ⟶ nativeTorusPair :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of TrineProduct))
    (criticalGlobalLabelToNative_mapsTo true)

/-- The existing physical-disc label adapter is this same identity pair map. -/
theorem physicalClassToNative_eq (B : DiscClass globalEquators) :
    trinePhysicalDiscClassToNative true B =
      TopPair.singularHomologyMap globalToNativePair Zₘ 2 B := rfl

/-- The full original relative hemisphere class, after restoring its
native label, equals the original class used in the coefficient calculation. -/
theorem physicalClassToNative_hemisphere (j : Fin 3 × Bool) :
    trinePhysicalDiscClassToNative true (trineNativeEquatorHemisphereClass j) =
      nativeTorusHemisphereClass j := by
  rw [physicalClassToNative_eq]
  change TopPair.singularHomologyMap globalToNativePair Zₘ 2
    (TopPair.singularHomologyMap trineEquatorNestedPair Zₘ 2 (Torus.hemisphere j)) = _
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
  have hp : trineEquatorNestedPair ≫ globalToNativePair = nativeTorusReassociation := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro p
    rfl
  rw [hp]
  exact nativeTorusHemisphereClass_reassociation j

variable {K : Type} [Field K]

/-- The existing native coefficient of each actual original hemisphere,
including its original upper boundary label. -/
theorem boundaryWeight_hemisphere (lambda : Fin 3 → Kˣ) (j : Fin 3 × Bool) :
    trineNativeBoundaryWeight lambda true (trineNativeEquatorHemisphereClass j) =
      lambda j.1 := by
  rw [trineNativeBoundaryWeight_eq_character, physicalClassToNative_hemisphere]
  exact nativeTorusCharacter_hemisphere lambda j

/-- The original common-background brane on the same physical equator
support is its pullback by the actual ambient identity. -/
def boundaryBrane (lambda : Fin 3 → Kˣ) :=
  (nativeBranes lambda true).pullback globalToNativePair

/-- Every original full relative class has exactly its existing native
boundary character; no selected or substitute weighting is introduced. -/
theorem boundaryBrane_evaluate (lambda : Fin 3 → Kˣ) (B : DiscClass globalEquators) :
    ((boundaryBrane lambda).evaluate B).toMul = trineNativeBoundaryWeight lambda true B := by
  rw [boundaryBrane, BackgroundBrane.evaluate_pullback, nativeBranes_evaluate,
    trineNativeBoundaryWeight_eq_character, physicalClassToNative_eq]
  rfl

theorem boundaryBrane_hemisphere (lambda : Fin 3 → Kˣ) (j : Fin 3 × Bool) :
    ((boundaryBrane lambda).evaluate (trineNativeEquatorHemisphereClass j)).toMul =
      lambda j.1 := by
  rw [boundaryBrane_evaluate, boundaryWeight_hemisphere]

/-- Sum the existing native boundary coefficient on the complete original
native Maslov-two marked evaluation fibre. -/
def nativeWeightedCount (lambda : Fin 3 → Kˣ) (p : globalEquators) : K :=
  letI := Fintype.ofFinite
    (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p)
  ∑ u : MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p,
    (trineNativeBoundaryWeight lambda true u.1.val : K)

theorem nativeWeightedCount_eq_sum (lambda : Fin 3 → Kˣ) (p : globalEquators) :
    nativeWeightedCount lambda p = ∑ j : Fin 3 × Bool, (lambda j.1 : K) := by
  calc
    nativeWeightedCount lambda p =
        ∑ j : Fin 3 × Bool,
          (trineNativeBoundaryWeight lambda true (trineNativeEquatorHemisphereClass j) : K) :=
      sum_evaluationFiber p (fun B ↦ (trineNativeBoundaryWeight lambda true B : K))
    _ = _ := Finset.sum_congr rfl fun j _ ↦
      congrArg (fun z : Kˣ ↦ (z : K)) (boundaryWeight_hemisphere lambda j)

/-- The whole native weighted fibre is the existing disc potential of the
original brane, including all of its relative-class weights. -/
theorem potential_eq_nativeWeightedCount (lambda : Fin 3 → Kˣ) (p : globalEquators) :
    discPotential J₀ (boundaryBrane lambda) (trineNativeBoundaryMaslov true) p =
      nativeWeightedCount lambda p := by
  calc
    _ = ∑ j : Fin 3 × Bool,
        (Additive.toMul ((boundaryBrane lambda).evaluate (trineNativeEquatorHemisphereClass j)) : Kˣ).val :=
      potential_eq_sum (boundaryBrane lambda) p
    _ = ∑ j : Fin 3 × Bool, (lambda j.1 : K) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg (fun z : Kˣ ↦ (z : K)) (boundaryBrane_hemisphere lambda j)
    _ = _ := (nativeWeightedCount_eq_sum lambda p).symm

theorem nativeWeightedCount_eq_zero [CharP K 2]
    (lambda : Fin 3 → Kˣ) (p : globalEquators) : nativeWeightedCount lambda p = 0 := by
  rw [nativeWeightedCount_eq_sum, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Fintype.sum_bool]
  exact CharTwo.add_self_eq_zero _

theorem potential_eq_zero [CharP K 2] (lambda : Fin 3 → Kˣ) (p : globalEquators) :
    discPotential J₀ (boundaryBrane lambda) (trineNativeBoundaryMaslov true) p = 0 := by
  rw [potential_eq_nativeWeightedCount, nativeWeightedCount_eq_zero]

/-- The entire original frozen fibre of the same retained height datum,
with its existing native coefficient on each actual integral class. -/
def selectedNativeWeightedCount {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (lambda : Fin 3 → Kˣ) (p : globalEquators) : K :=
  letI := Fintype.ofFinite
    (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
      (trineNativeBoundaryMaslov true) p)
  ∑ u : MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
    (trineNativeBoundaryMaslov true) p,
      (trineNativeBoundaryWeight lambda true u.1.val : K)

theorem selectedNativeWeightedCount_eq_sum {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (lambda : Fin 3 → Kˣ) (p : globalEquators) :
    selectedNativeWeightedCount F a lambda p = ∑ j : Fin 3 × Bool, (lambda j.1 : K) := by
  calc
    selectedNativeWeightedCount F a lambda p =
        ∑ j : Fin 3 × Bool,
          (trineNativeBoundaryWeight lambda true (trineNativeEquatorHemisphereClass j) : K) :=
      sum_selectedEvaluationFiber F a p
        (fun B ↦ (trineNativeBoundaryWeight lambda true B : K))
    _ = _ := Finset.sum_congr rfl fun j _ ↦
      congrArg (fun z : Kˣ ↦ (z : K)) (boundaryWeight_hemisphere lambda j)

theorem selectedPotential_eq_nativeWeightedCount {ε : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (lambda : Fin 3 → Kˣ) (p : globalEquators) :
    discPotential ((F.data a).complexStructure.freezeSmooth 1) (boundaryBrane lambda)
      (trineNativeBoundaryMaslov true) p = selectedNativeWeightedCount F a lambda p := by
  calc
    _ = ∑ j : Fin 3 × Bool,
        (Additive.toMul ((boundaryBrane lambda).evaluate (trineNativeEquatorHemisphereClass j)) : Kˣ).val :=
      selectedPotential_eq_sum F a (boundaryBrane lambda) p
    _ = ∑ j : Fin 3 × Bool, (lambda j.1 : K) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg (fun z : Kˣ ↦ (z : K)) (boundaryBrane_hemisphere lambda j)
    _ = _ := (selectedNativeWeightedCount_eq_sum F a lambda p).symm

/-- Both hemispheres cancel at every factor for the actual selected
time-one datum.  Its family, parameter and coefficients stay fixed. -/
theorem selectedNativeWeightedCount_eq_zero [CharP K 2] {ε : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (lambda : Fin 3 → Kˣ) (p : globalEquators) :
    selectedNativeWeightedCount F a lambda p = 0 := by
  rw [selectedNativeWeightedCount_eq_sum, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Fintype.sum_bool]
  exact CharTwo.add_self_eq_zero _

theorem selectedPotential_eq_zero [CharP K 2] {ε : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (lambda : Fin 3 → Kˣ) (p : globalEquators) :
    discPotential ((F.data a).complexStructure.freezeSmooth 1) (boundaryBrane lambda)
      (trineNativeBoundaryMaslov true) p = 0 := by
  rw [selectedPotential_eq_nativeWeightedCount, selectedNativeWeightedCount_eq_zero]

/-- The paper's prescribed inverse circulation convention is retained
without any further coefficient choice. -/
theorem selectedPotential_inverse_circulation_eq_zero [CharP K 2] {ε : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (f : Fin 3 → Kˣ) (p : globalEquators) :
    discPotential ((F.data a).complexStructure.freezeSmooth 1)
      (boundaryBrane (fun i ↦ (f i)⁻¹)) (trineNativeBoundaryMaslov true) p = 0 :=
  selectedPotential_eq_zero F a (fun i ↦ (f i)⁻¹) p

end JainFirst.Pairwise.NativeHeightTorus
