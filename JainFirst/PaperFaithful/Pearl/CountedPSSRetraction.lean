module

public import JainFirst.PaperFaithful.Pearl.UnaryLocalPSS
import all JainFirst.PaperFaithful.PearlSteps
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.PSSComparison

/-!
# A counted pearl-side PSS retraction

The graph needs injection from the local product homology. The forward and
reverse maps and the pearl composite homotopy already give that injection.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {R Λ : Type} [CommRing R] [AddCommMonoid Λ]
  (P F : CochainComplex (ModuleCat.{0} R) (ZMod 2)) (GP GF : ZMod 2 → Type)

/-- Three actual finite-count problems on the specified pearl and chord generators. -/
structure PSSRetractionData where
  pearlBasis : ∀ p, Module.Basis (GP p) R (P.X p)
  chordBasis : ∀ p, Module.Basis (GF p) R (F.X p)
  forward : ∀ p, MapFamily (GP p) (GF p) Λ
  reverse : ∀ p, MapFamily (GF p) (GP p) Λ
  pearlHomotopy : ∀ p q, MapFamily (GP p) (GP q) Λ

namespace PSSRetractionData

variable {P F GP GF} (D : PSSRetractionData (Λ := Λ) P F GP GF)

abbrev FiniteFibres : Prop :=
  (∀ p, (D.forward p).FiniteFibres) ∧ (∀ p, (D.reverse p).FiniteFibres) ∧
    ∀ p q, (D.pearlHomotopy p q).FiniteFibres

variable [∀ p, Fintype (GP p)] [∀ p, Fintype (GF p)]
  (hf : D.FiniteFibres) (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)

/-- Forward PSS counted in the two specified bases after weighting. -/
@[expose] def forwardMap (p : ZMod 2) : P.X p ⟶ F.X p :=
  ModuleCat.ofHom ((D.forward p).basedMap (hf.1 p) φ (D.pearlBasis p) (D.chordBasis p))

/-- Reverse PSS counted in those same bases. -/
@[expose] def reverseMap (p : ZMod 2) : F.X p ⟶ P.X p :=
  ModuleCat.ofHom ((D.reverse p).basedMap (hf.2.1 p) φ (D.chordBasis p) (D.pearlBasis p))

/-- The actual counted pearl homotopy, with the same coefficient specialization. -/
@[expose] def pearlHomotopyMap (p q : ZMod 2) : P.X p ⟶ P.X q :=
  ModuleCat.ofHom ((D.pearlHomotopy p q).basedMap (hf.2.2 p q) φ (D.pearlBasis p) (D.pearlBasis q))

/-- The two chain equations, pearl homotopy degree and pearl composite identity
on these counted maps. -/
@[expose] def BoundaryAcceptance : Prop :=
  (∀ i j, D.forwardMap hf φ i ≫ F.d i j = P.d i j ≫ D.forwardMap hf φ j) ∧
  (∀ i j, D.reverseMap hf φ i ≫ P.d i j = F.d i j ≫ D.reverseMap hf φ j) ∧
  (∀ i j, ¬ (ComplexShape.up (ZMod 2)).Rel j i → D.pearlHomotopyMap hf φ i j = 0) ∧
  ∀ i, D.forwardMap hf φ i ≫ D.reverseMap hf φ i =
    dNext i (D.pearlHomotopyMap hf φ) + prevD i (D.pearlHomotopyMap hf φ) + 𝟙 (P.X i)

variable (h : D.BoundaryAcceptance hf φ)

/-- The actual counted forward PSS chain map. -/
@[expose] def chainForward : P ⟶ F where
  f := D.forwardMap hf φ
  comm' i j _ := h.1 i j

/-- The actual counted reverse PSS chain map. -/
@[expose] def chainReverse : F ⟶ P where
  f := D.reverseMap hf φ
  comm' i j _ := h.2.1 i j

/-- The counted homotopy contracts the pearl composite to the identity. -/
def pearlRetraction : Homotopy (D.chainForward hf φ h ≫ D.chainReverse hf φ h) (𝟙 P) where
  hom := D.pearlHomotopyMap hf φ
  zero := h.2.2.1
  comm := h.2.2.2

theorem homologyMap_forward_leftInverse (p : ZMod 2) :
    Function.LeftInverse (homologyMap (D.chainReverse hf φ h) p)
      (homologyMap (D.chainForward hf φ h) p) := by
  have he : homologyMap (D.chainForward hf φ h) p ≫
      homologyMap (D.chainReverse hf φ h) p = 𝟙 (P.homology p) := by
    simpa only [homologyMap_comp, homologyMap_id] using (D.pearlRetraction hf φ h).homologyMap_eq p
  intro x
  exact congrArg (fun f : P.homology p ⟶ P.homology p ↦ f x) he

end PSSRetractionData

section Periodic

variable (w : Λ →+ Additive Kˣ) (P F : FloerTensor.PeriodicComplex K)

/-- Existence of the actual counted forward, reverse and pearl homotopy families
and their one-sided boundary identities, for the fixed character and complexes. -/
@[expose] def CappedCountedPSSRetraction : Prop :=
  ∃ (GP GF : ZMod 2 → Type)
    (fp : ∀ i, Fintype (GP i)) (ff : ∀ i, Fintype (GF i)),
    letI := fp
    letI := ff
    ∃ (D : PSSRetractionData (Λ := Λ) P F GP GF) (hf : D.FiniteFibres),
      D.BoundaryAcceptance hf (FloerCountData.weightSpecialization w)

/-- The accepted full comparison supplies this same counted one-sided comparison. -/
theorem cappedCountedPSSRetraction_of_full (h : CappedCountedPSSAcceptance w P F) :
    CappedCountedPSSRetraction w P F := by
  obtain ⟨GP, GF, fp, ff, D, hf, S, hs, ha⟩ := h
  let := fp
  let := ff
  let E : PSSRetractionData (Λ := Λ) P F GP GF :=
    { pearlBasis := D.pearlBasis
      chordBasis := D.chordBasis
      forward := D.forward
      reverse := D.reverse
      pearlHomotopy := D.pearlHomotopy }
  let hE : E.FiniteFibres := ⟨hf.1, hf.2.1, hf.2.2.1⟩
  have hc := comparisonBoundaryAcceptance_of_finalPSS _ _ S D hf _ hs ha
  exact ⟨GP, GF, fp, ff, E, hE, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2.1⟩

theorem homology_nontrivial_of_countedPSSRetraction
    (h : CappedCountedPSSRetraction w P F) (p : ZMod 2)
    (hP : Nontrivial (P.homology p)) : Nontrivial (F.homology p) := by
  obtain ⟨GP, GF, fp, ff, D, hf, hc⟩ := h
  let := fp
  let := ff
  let := hP
  exact (D.homologyMap_forward_leftInverse hf _ hc p).injective.nontrivial

/-- Exact one-sided comparisons suffice at the same two global source complexes. -/
theorem sourceSelfNonzero_of_countedPeriodicRetractions
    {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q) (n m : ℕ)
    (P : Fin n → FloerTensor.PeriodicComplex K) (R : Fin m → FloerTensor.PeriodicComplex K)
    (hP : ∀ v, Nontrivial ((P v).homology 0)) (hR : ∀ e, Nontrivial ((R e).homology 0))
    (hV : CappedCountedPSSRetraction w (tensorSelfComplex n P) (C.homComplex .vertex .vertex))
    (hE : CappedCountedPSSRetraction w (tensorSelfComplex m R) (C.homComplex .edge .edge)) :
    V4.SourceSelfNonzero C :=
  ⟨total_nonzero_of_even C .vertex (homology_nontrivial_of_countedPSSRetraction _ _ _ hV 0
      (tensorSelfComplex_even_nontrivial n P hP)),
    total_nonzero_of_even C .edge (homology_nontrivial_of_countedPSSRetraction _ _ _ hE 0
      (tensorSelfComplex_even_nontrivial m R hR))⟩

end Periodic

end JainFirst.PaperFaithful.Pearl
