module

public import JainFirst.Pairwise.NativeHeightTrineFibre
public import JainFirst.Pairwise.TrineRoundPotential
public import JainFirst.Pairwise.TrineHeightCriticalWeight
import all JainFirst.Pairwise.NativeCoefficientAssembly
import all JainFirst.Pairwise.TrineGlobalStrips

/-!
# Actual native lower-trine coefficients and potentials

The physical lower label and the original native trine label are identical.
Their actual ambient-identity pair map acts identically on every original
relative class. Thus the existing native boundary character and shared
background brane supply the weights of the entire true determinant-Maslov-two
fibre. No independent normalization, finite-fibre assumption, coefficient
extension, or replacement count is introduced.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeHeightTrine

open Floer Floer.V4 TrineAmbient NativeTrineWeights NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "J₀" => triangleProductStructure

/-- The literal ambient identity restores the original native lower label. -/
def globalToNativePair :
    TopPair.ofSubset (X := TopCat.of TrineProduct) globalTrine ⟶ nativeLabelPair false :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of TrineProduct))
    (criticalGlobalLabelToNative_mapsTo false)

/-- This is the identity of the actual pair, including its original support. -/
theorem globalToNativePair_eq_id :
    globalToNativePair = 𝟙 (TopPair.ofSubset (X := TopCat.of TrineProduct) globalTrine) :=
  TopPair.ofSubsetMap_id (criticalGlobalLabelToNative_mapsTo false)

/-- The existing physical-disc adapter is precisely that same pair map. -/
theorem physicalClassToNative_eq_map (B : DiscClass globalTrine) :
    trinePhysicalDiscClassToNative false B =
      TopPair.singularHomologyMap globalToNativePair Zₘ 2 B := rfl

/-- Every full original relative class is unchanged by the actual lower label adapter. -/
theorem physicalClassToNative_eq (B : DiscClass globalTrine) :
    trinePhysicalDiscClassToNative false B = B := by
  rw [physicalClassToNative_eq_map, globalToNativePair_eq_id,
    TopPair.singularHomologyMap_id]
  rfl

variable {K : Type} [Field K]

/-- The existing original boundary weight equals the native character
on that identical full integral class. -/
theorem boundaryWeight_eq_character (lambda : Fin 3 → Kˣ) (B : DiscClass globalTrine) :
    trineNativeBoundaryWeight lambda false B = (nativeTrineCharacter lambda B).toMul := by
  rw [trineNativeBoundaryWeight_eq_character, physicalClassToNative_eq]
  rfl

theorem boundaryWeight_diagonalBasis (lambda : Fin 3 → Kˣ) (i : Fin 3) :
    trineNativeBoundaryWeight lambda false (trineDiagonalBasis i) =
      chosenTrineUnits lambda i := by
  rw [boundaryWeight_eq_character]
  exact nativeTrineCharacter_diagonalBasis lambda i

/-- The paper's reciprocal circulation convention has the original
squared incident unit divided by the product of all three units. -/
theorem boundaryWeight_inverse_diagonalBasis (f : Fin 3 → Kˣ) (i : Fin 3) :
    trineNativeBoundaryWeight (fun j ↦ (f j)⁻¹) false (trineDiagonalBasis i) =
      (f i) ^ 2 * (∏ j : Fin 3, f j)⁻¹ := by
  rw [boundaryWeight_eq_character, nativeTrineCharacter_apply]
  exact doubledTrineUnitWeight_inverse_diagonalBasis f i

/-- The original shared-background brane is pulled back only along the
actual ambient identity, retaining its original relative character. -/
def boundaryBrane (lambda : Fin 3 → Kˣ) :=
  (nativeBranes lambda false).pullback globalToNativePair

theorem boundaryBrane_evaluate (lambda : Fin 3 → Kˣ) (B : DiscClass globalTrine) :
    ((boundaryBrane lambda).evaluate B).toMul = trineNativeBoundaryWeight lambda false B := by
  rw [boundaryBrane, BackgroundBrane.evaluate_pullback, nativeBranes_evaluate,
    trineNativeBoundaryWeight_eq_character, physicalClassToNative_eq_map]
  rfl

theorem boundaryBrane_diagonalBasis (lambda : Fin 3 → Kˣ) (i : Fin 3) :
    ((boundaryBrane lambda).evaluate (trineDiagonalBasis i)).toMul =
      chosenTrineUnits lambda i := by
  rw [boundaryBrane_evaluate, boundaryWeight_diagonalBasis]

/-- Sum the already constructed native coefficient over the complete
original true determinant-Maslov-two fibre. -/
def nativeWeightedCount (lambda : Fin 3 → Kˣ) (p : globalTrine) : K :=
  letI := Fintype.ofFinite
    (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p)
  ∑ u : MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p,
    (trineNativeBoundaryWeight lambda false u.1.val : K)

theorem nativeWeightedCount_eq_sum (lambda : Fin 3 → Kˣ) (p : globalTrine) :
    nativeWeightedCount lambda p = ∑ i : Fin 3, (chosenTrineUnits lambda i : K) := by
  calc
    _ = ∑ i : Fin 3, (trineNativeBoundaryWeight lambda false (trineDiagonalBasis i) : K) :=
      sum_evaluationFiber p (fun B ↦ (trineNativeBoundaryWeight lambda false B : K))
    _ = _ := Finset.sum_congr rfl fun i _ ↦
      congrArg (fun z : Kˣ ↦ (z : K)) (boundaryWeight_diagonalBasis lambda i)

/-- Readback to the existing full original round potential changes
neither its relative class nor its coefficient on any fibre element. -/
theorem nativeWeightedCount_eq_round (lambda : Fin 3 → Kˣ) (p : globalTrine) :
    nativeWeightedCount lambda p = nativeRoundTrinePotential lambda p := by
  let := Fintype.ofFinite
    (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p)
  let := Fintype.ofFinite
    (MaslovTwoEvaluationFiber J₀ (fun B ↦ trineRelativeMaslov B) p)
  unfold nativeWeightedCount nativeRoundTrinePotential roundTriangleWeightedCount
  apply Fintype.sum_equiv (relativeFibreEquiv p)
  intro u
  exact congrArg (fun z : Kˣ ↦ (z : K))
    (boundaryWeight_eq_character lambda u.1.val)

theorem potential_eq_nativeWeightedCount (lambda : Fin 3 → Kˣ) (p : globalTrine) :
    discPotential J₀ (boundaryBrane lambda) (trineNativeBoundaryMaslov false) p =
      nativeWeightedCount lambda p := by
  calc
    _ = ∑ i : Fin 3,
        (Additive.toMul ((boundaryBrane lambda).evaluate (trineDiagonalBasis i)) : Kˣ).val :=
      potential_eq_sum (boundaryBrane lambda) p
    _ = ∑ i : Fin 3, (chosenTrineUnits lambda i : K) :=
      Finset.sum_congr rfl fun i _ ↦
        congrArg (fun z : Kˣ ↦ (z : K)) (boundaryBrane_diagonalBasis lambda i)
    _ = _ := (nativeWeightedCount_eq_sum lambda p).symm

/-- The entire native fibre vanishes at the original compatible units,
with no regularity or finiteness hypothesis. -/
theorem nativeWeightedCount_eq_zero [CharP K 2] (lambda : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0) (p : globalTrine) :
    nativeWeightedCount lambda p = 0 :=
  (nativeWeightedCount_eq_round lambda p).trans
    (nativeRoundTrinePotential_eq_zero lambda hflow p)

theorem potential_eq_zero [CharP K 2] (lambda : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0) (p : globalTrine) :
    discPotential J₀ (boundaryBrane lambda) (trineNativeBoundaryMaslov false) p = 0 :=
  (potential_eq_nativeWeightedCount lambda p).trans
    (nativeWeightedCount_eq_zero lambda hflow p)

/-- The same original circulation units give the paper's actual lower potential. -/
theorem potential_inverse_circulation_eq_zero [CharP K 2] (f : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, (f i : K) = 0) (p : globalTrine) :
    discPotential J₀ (boundaryBrane (fun i ↦ (f i)⁻¹))
      (trineNativeBoundaryMaslov false) p = 0 := by
  apply potential_eq_zero
  simpa only [Units.val_inv_eq_inv_val, inv_inv] using hflow

end JainFirst.Pairwise.NativeHeightTrine
