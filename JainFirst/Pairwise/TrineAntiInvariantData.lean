module

public import JainFirst.Pairwise.TrineAntiInvariantExtension
public import JainFirst.Native.StripReversalOddHamiltonian
public import JainFirst.Native.StripReversalTopology

/-! Global trine Floer data with the prescribed local structures, odd
Hamiltonian and literal antipodal strip reversal. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A globally anti-invariant native datum with the fixed balanced Hamiltonian. -/
def antipodalData (ε : ℝ) : StripData trineProductForm where
  hamiltonian := ⟨fun p : ℝ × TrineProduct ↦ globalHamiltonian ε p.2,
    (contMDiff_globalHamiltonian ε).comp contMDiff_snd⟩
  complexStructure := ContMDiffAlmostComplexStructureFamily.const
    (antipodalStructure.toContMDiff ⊤)
  tame := by
    intro t x v hv
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.tames_iff.mp antipodalStructure_compatible.tames x v hv
  invariant := by
    intro t x v w
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const,
      SmoothAlmostComplexStructure.toContMDiff_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.invariant_iff.mp antipodalStructure_compatible.invariant x v w

@[simp] theorem antipodalData_hamiltonian (ε t : ℝ) (p : TrineProduct) :
    (antipodalData ε).hamiltonian (t, p) = globalHamiltonian ε p := rfl

@[simp] theorem antipodalData_structure (ε t : ℝ) (p : TrineProduct)
    (v : TangentSpace I₃ p) :
    (antipodalData ε).complexStructure.tangentEndomorphism (t, p) v =
      antipodalStructure p v := by
  rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply, antipodalData,
    ContMDiffAlmostComplexStructureFamily.freeze_const,
    SmoothAlmostComplexStructure.toContMDiff_apply]

/-- On the fixed closed model region the original native datum is retained. -/
theorem antipodalData_structure_eq_global (ε t : ℝ) {p : TrineProduct}
    (hp : p ∈ closedModelNeighborhood) (v : TangentSpace I₃ p) :
    (antipodalData ε).complexStructure.tangentEndomorphism (t, p) v =
      (globalData ε).complexStructure.tangentEndomorphism (t, p) v := by
  rw [antipodalData_structure, globalData_structure]
  exact congrArg (fun L ↦ L v) (antipodalStructure_eq_model hp)

/-- The derivative anti-invariance holds globally, at every strip time. -/
theorem antipodalData_anti (ε t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p) :
    (antipodalData ε).complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          ((antipodalData ε).complexStructure.tangentEndomorphism (t, p) v) := by
  rw [antipodalData_structure, antipodalData_structure]
  exact antipodalStructure_anti p v

/-- All geometric premises of the actual native strip reversal are discharged
for this datum. Regularity and count construction are separate assertions. -/
def antipodalData_reversal (ε : ℝ) :
    StripAntiSymmetry (antipodalData ε) globalTrine globalEquators :=
  StripAntiSymmetry.ofOddHamiltonian (antipodalData ε) globalTrine globalEquators
    ⟨ambientAntipode, contMDiff_ambientAntipode⟩ ambientAntipode_twice
    ambientAntipode_globalTrine ambientAntipode_globalEquators ambientAntipode_antiForm
    (antipodalData_anti ε) (fun _ p ↦ globalHamiltonian_antipodal ε p)

end JainFirst.Pairwise.TrineAmbient
