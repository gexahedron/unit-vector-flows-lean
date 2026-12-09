module

public import JainFirst.Pairwise.TrineAntiInvariantData
public import JainFirst.Pairwise.NativeWindingLocalCounts

/-! The reference-independent local count for the constructed global
anti-invariant trine family. No prescribed-structure datum is left as a premise. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold LaurentPolynomial

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeTorusWeights BoundaryWindingParity
  WindingDeformation NativeBoundaryWinding

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The scaled family used in the local count has the actual global strip reversal. -/
def scaledAntipodalData_reversal (ε : ℝ) :
    StripAntiSymmetry ((antipodalData 1).scaleHamiltonian ε) globalTrine globalEquators :=
  StripAntiSymmetry.ofOddHamiltonian ((antipodalData 1).scaleHamiltonian ε)
    globalTrine globalEquators ⟨ambientAntipode, contMDiff_ambientAntipode⟩
    ambientAntipode_twice ambientAntipode_globalTrine ambientAntipode_globalEquators
    ambientAntipode_antiForm (antipodalData_anti 1) (by
      intro t p
      rw [scaleHamiltonian_trine_hamiltonian (antipodalData 1)
        (antipodalData_hamiltonian 1),
        scaleHamiltonian_trine_hamiltonian (antipodalData 1)
          (antipodalData_hamiltonian 1)]
      exact globalHamiltonian_antipodal ε p)

/-- For the constructed anti-invariant family, one smallness threshold gives
both complete low-energy native counts and every choice of winding references. -/
theorem exists_antipodal_native_firstJet_count
    {F : Type} [Field F] [CharP F 2] (lambda : Fin 3 → Fˣ)
    (C : ℝ) (hC : 2 ≤ C) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀), ∀ other : Bool,
      ∃ e : Bool ≃ FilteredIsolatedStrip (C * ε)
          (nativeLabelChord (prescribedArcChord ((antipodalData 1).scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian (antipodalData 1) (antipodalData_hamiltonian 1) ε) other true))
          (nativeLabelChord (prescribedArcChord ((antipodalData 1).scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian (antipodalData 1) (antipodalData_hamiltonian 1) ε) other false)),
        letI := Fintype.ofEquiv Bool e
        ∀ reference : ∀ x : HamiltonianChord ((antipodalData 1).scaleHamiltonian ε)
            (nativeLabels false) (nativeLabels true),
          Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle ((antipodalData 1).scaleHamiltonian ε) x),
        firstJet (filteredLaurentCount
          (input := nativeLabelChord (prescribedArcChord ((antipodalData 1).scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian (antipodalData 1) (antipodalData_hamiltonian 1) ε) other true))
          (output := nativeLabelChord (prescribedArcChord ((antipodalData 1).scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian (antipodalData 1) (antipodalData_hamiltonian 1) ε) other false)) reference lambda (C * ε)) =
          (⟨0, (globalArcWeight lambda other false ε hε.1 : F)⟩ : DualNumber F) := by
  exact exists_scaledTrine_native_firstJet_count lambda (antipodalData 1)
    (antipodalData_hamiltonian 1) isClosed_closedModelNeighborhood
    globalIntersection_subset_interior_closedModelNeighborhood
    (fun t _ p hp w ↦ by
      rw [antipodalData_structure]
      exact congrArg (fun L ↦ L w) (antipodalStructure_eq_model hp)) C hC

end JainFirst.Pairwise.TrineAmbient
