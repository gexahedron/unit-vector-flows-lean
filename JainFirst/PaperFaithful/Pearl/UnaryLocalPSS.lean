module

public import JainFirst.PaperFaithful.Pearl.UnaryPearlComplex
public import JainFirst.PaperFaithful.FinalPSS
public import JainFirst.PaperFaithful.PearlSteps
import all JainFirst.PaperFaithful.FinalPSS

/-!
# Counted PSS for the periodic unary pearl complexes

The two comparisons have the actual graph self complexes as targets. Their four
finite count families and their separately specified source maps use the fixed
character, reference caps, and generators.
-/

public noncomputable section

open CategoryTheory
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false

variable {Λ : Type} [AddCommMonoid Λ]
  (w : Λ →+ Additive Kˣ) (P F : FloerTensor.PeriodicComplex K)

/-- The genuine counted PSS comparisons and the identities on the specified source maps.
The count data use the same two complexes throughout. -/
@[expose] def CappedCountedPSSAcceptance : Prop :=
  ∃ (GP GF : ZMod 2 → Type)
    (fp : ∀ i, Fintype (GP i)) (ff : ∀ i, Fintype (GF i)),
    letI := fp
    letI := ff
    ∃ (D : ComparisonData (Λ := Λ) P F GP GF) (hf : D.FiniteFibres)
      (S : FinalPSSData P F),
      FinalPSSSourceAssertion P F S ∧
      FinalPSSAdaptation P F S D hf (FloerCountData.weightSpecialization w)

theorem periodicComparison_of_cappedCountedPSS
    (h : CappedCountedPSSAcceptance w P F) : PeriodicComparison F P := by
  obtain ⟨GP, GF, fp, ff, D, hf, S, hs, ha⟩ := h
  let := fp
  let := ff
  exact periodicComparison_symm_of_countedAcceptance D hf _
    (comparisonBoundaryAcceptance_of_finalPSS _ _ S D hf _ hs ha)

/-- The local homology computations and actual counted PSS comparisons imply the
two nonvanishing statements for the specified global source category. -/
theorem sourceSelfNonzero_of_cappedCountedPeriodicProducts
    {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q) (n m : ℕ)
    (P : Fin n → FloerTensor.PeriodicComplex K) (R : Fin m → FloerTensor.PeriodicComplex K)
    (hP : ∀ v, Nontrivial ((P v).homology 0))
    (hR : ∀ e, Nontrivial ((R e).homology 0))
    (hV : CappedCountedPSSAcceptance w (tensorSelfComplex n P) (C.homComplex .vertex .vertex))
    (hE : CappedCountedPSSAcceptance w (tensorSelfComplex m R) (C.homComplex .edge .edge)) :
    V4.SourceSelfNonzero C :=
  sourceSelfNonzero_of_periodicProducts C n m P R hP hR
    (periodicComparison_of_cappedCountedPSS _ _ _ hV)
    (periodicComparison_of_cappedCountedPSS _ _ _ hE)

end JainFirst.PaperFaithful.Pearl
