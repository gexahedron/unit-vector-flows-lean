module

public import JainFirst.Unconditional.CylindricalEndData.Boundary.Structures
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
import all JainFirst.Pairwise.MixedStageRoundData
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-!
# Item 3: the false indices of the manuscript's structures

* `falseSeedRound`: with `Jref = J₀` and `upper (s, false) = J₀`, the aligned Cayley reference of a false index is the
  Cayley path from `J₀` to itself, constant `J₀` (`cayleyPath_self`); its height datum is literally
  `mixedStageRoundData a = sphereHeightStripData (roundReferenceStripData _) a`.
* `falseBaseCoefficientZero`: the seed of a false index has the structure `J₀ = Jref` everywhere, so `base_eq` reads
  `J₀ = J₀ (1 + C₀)(1 − C₀)⁻¹` with `1 − C₀` invertible (`base_valid`, the Cayley ball); `J₀² = −1` gives `C₀ = 0`
  (`compatibleCayleyFormula_eq_self`).
* `falseEndGenericAxes`: the false end brane is the stage brane (`nativeTraceEndStageParam … (s, false) =
  nativeStageParam s`) and the seed has the height Hamiltonian of `mixedStageRoundData a`, so the endpoint
  nondegeneracy of the seeds at the false indices is `GenericHeightAxes G φ a`
  (`nondegenerateChordEndpoints_iff_of_hamiltonian`).
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Boundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.OrdinaryStage JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

/-! ## The Cayley formula takes the value of the centre only at `0` -/

/-- In the Cayley chart about a complex structure `j` (`j² = −1`), the formula `j (1 + C)(1 − C)⁻¹` with `1 − C`
invertible equals `j` only at `C = 0`. -/
theorem compatibleCayleyFormula_eq_self {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j C : W →L[ℝ] W} (hj : j * j = -1) (hC : IsUnit (1 - C))
    (h : compatibleCayleyFormula j C = j) : C = 0 := by
  unfold compatibleCayleyFormula at h
  have h₁ : j * (1 + C) = j * (1 - C) := by
    have h' : j * (1 + C) * Ring.inverse (1 - C) * (1 - C) = j * (1 - C) :=
      congrArg (· * (1 - C)) h
    rwa [mul_assoc (j * (1 + C)), Ring.inverse_mul_cancel _ hC, mul_one] at h'
  have h₂ : (1 : W →L[ℝ] W) + C = 1 - C := by
    have h' : -j * (j * (1 + C)) = -j * (j * (1 - C)) := congrArg (fun A ↦ -j * A) h₁
    rwa [← mul_assoc, ← mul_assoc, neg_mul, hj, neg_neg, one_mul, one_mul] at h'
  have h₃ : (2 : ℝ) • C = 0 := by
    rw [two_smul]
    have h' := congrArg (fun A ↦ A - (1 - C)) h₂
    simp only [sub_self] at h'
    rw [← h']
    abel
  exact (smul_eq_zero.mp h₃).resolve_left two_ne_zero

/-! ## The seeds of the false indices -/

section Seeds

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)

/-- Height data over references with the same complex structure are equal (the height datum keeps the reference
structure and replaces only the Hamiltonian). -/
theorem sphereHeightStripData_eq_of_complexStructure_eq {A B : StripData σ}
    (h : A.complexStructure = B.complexStructure) (a : Dart E → Vec3) :
    sphereHeightStripData A a = sphereHeightStripData B a := by
  cases A
  cases B
  cases h
  rfl

/-- The aligned reference of a false index has the constant round structure. -/
theorem originalReference_false_complexStructure (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ)
    (hUpper : ∀ i, (σ).Compatible (boundaryUpper Φ i)) (s : Finset E) :
    (originalReference hJ₀ (boundaryUpper Φ) hUpper (s, false)).complexStructure =
      (roundReferenceStripData (Dart E)).complexStructure := by
  ext ⟨t, x⟩ v
  have hpath : (hJ₀).cayleyPath (hUpper (s, false)).tames t = J₀ := (hJ₀).cayleyPath_self t
  have h₁ := nativeCylindricalEndReferenceFamily_apply hJ₀ (hUpper (s, false)) t x v
  rw [hpath] at h₁
  exact h₁

variable (E) in
/-- **Item 3 (false-seed equality).** -/
theorem falseSeedRound : FalseSeedRound E := by
  intro Φ hUpper a s
  exact sphereHeightStripData_eq_of_complexStructure_eq
    (originalReference_false_complexStructure Φ hUpper s) a

/-- The seed of a false index is `J₀` at every point and time. -/
theorem originalHeightData_false_tangentEndomorphism (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ)
    (hUpper : ∀ i, (σ).Compatible (boundaryUpper Φ i)) (a : Dart E → Vec3) (s : Finset E)
    (q : ℝ × Mₛ) :
    (originalHeightData hJ₀ (boundaryUpper Φ) hUpper a (s, false)).complexStructure.tangentEndomorphism q =
      (J₀).toEndomorphism q.2 := by
  rw [falseSeedRound E Φ hUpper a s]
  rfl

variable (E) in
/-- **Item 3 (zero base coefficient).** -/
theorem falseBaseCoefficientZero : FalseBaseCoefficientZero E := by
  intro Φ hUpper a U Q s q
  have hbase := Q.base_eq (s, false) q
  rw [originalHeightData_false_tangentEndomorphism Φ hUpper a s q] at hbase
  have hunit : IsUnit (1 - (show (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))
      from Q.baseCoefficient (s, false) q)) :=
    SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall (V := Dart E → EuclideanSpace ℝ (Fin 2))
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (Q.base_valid (s, false) q))
  have hj : (show (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) from
      (J₀).toEndomorphism q.2) *
      (show (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) from
        (J₀).toEndomorphism q.2) = -1 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
    exact (J₀).square_neg q.2
  exact compatibleCayleyFormula_eq_self hj hunit hbase.symm

end Seeds

section Axes

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

variable (V E) in
/-- **Item 3 (generic height axes from the end nondegeneracy at the false indices).** -/
theorem falseEndGenericAxes : FalseEndGenericAxes V E := by
  intro G φ edge R hR hsmall Jref hRef upper hUpper a hEnd stage
  exact (nondegenerateChordEndpoints_iff_of_hamiltonian
    (A := originalHeightData hRef upper hUpper a (stage, false)) (B := mixedStageRoundData a) (by rfl)
    (vertexBraneParam G φ) (nativeStageParam stage)).1 (hEnd stage)

end Axes

end JainFirst.Unconditional.CylindricalEndData.Boundary
