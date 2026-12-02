module

public import JainFirst.Pairwise.TrineWindingDeformation
public import JainFirst.Pairwise.WindingReferenceGauge

/-! Arbitrary local references give the same first-order coefficient
whenever the unmarked coefficient is zero. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators LaurentPolynomial

namespace JainFirst.Pairwise.TrineAmbient

open Floer BoundaryWindingParity WindingDeformation
set_option backward.isDefEq.respectTransparency false
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t p, D.hamiltonian (t,p) = globalHamiltonian ε p) (other : Bool)
  (old new : ∀ b, Path (0 : AddCircle (2 * Real.pi)) (semicirclePoint (2 * Real.pi) b))

/-- Restricting arbitrary endpoint references gives the usual two
integer corrections on the actual local translation quotient. -/
theorem prescribedModuliWinding_reference_change
    (q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) :
    prescribedModuliWinding D ε hH other new q =
      referenceChange old new false + prescribedModuliWinding D ε hH other old q -
        referenceChange old new true := by
  induction q using Quotient.inductionOn with
  | h u =>
      exact boundaryWinding_reference_change old new
        (prescribedStripAnglePath D ε hH other u.val)

/-- The first-order local coefficient needs no chosen normalization
of either endpoint reference. -/
theorem firstJet_prescribedLaurentCount_reference_independent
    {F : Type} [Field F] (lambda : Fin 3 → Fˣ) (C : ℝ)
    [Fintype (TrineLowEnergyIsolated D ε hH C other)]
    (hzero : ∑ q : TrineLowEnergyIsolated D ε hH C other,
      (trineModuliWeight lambda q.val.val : F) = 0) :
    firstJet (prescribedLaurentCount D ε hH other new lambda C) =
      firstJet (prescribedLaurentCount D ε hH other old lambda C) := by
  simp only [prescribedLaurentCount, prescribedModuliWinding_reference_change D ε hH other old new]
  exact firstJet_windingCount_shift_of_sum_zero _ _ _ _ hzero

end JainFirst.Pairwise.TrineAmbient
