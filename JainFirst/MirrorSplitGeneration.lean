module

public import JainFirst.AInfinityCohomology
public import JainFirst.EquatorCompletion
public import JainFirst.MatrixFactorizationCohomology
public import JainFirst.SplitGeneration
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FinCases

/-!
# From the generator comparison to mixed Floer nonvanishing

The exact-functor criterion applies once the split-closed extension and its shifted
Hom comparisons have been supplied. The comparison on the two parities of the
generator then gives the same linear comparison on all original objects. Nonorthogonality
uses their actual matrix factorization images over the regular critical completion.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject DirectSum

namespace JainFirst

universe k u v o s t

variable {K : Type k} [Field K] [CharP K 2]
  {O : Type o} {Q : ParityLinearQuiver.{o, v, k} K O} (C : AInfinityCategory Q)

/-- The cohomology of the periodic Hom of two factorizations, viewed over the ground field. -/
abbrev periodicHomologyOver (K : Type k) [CommRing K] {R : Type u} [CommRing R] [Algebra K R]
    {w : R} (X Y : TauCeti.MatrixFactorization R w) (p : ZMod 2) : ModuleCat.{u} K :=
  (ModuleCat.restrictScalars (algebraMap K R)).obj
    ((MatrixFactorization.periodicHom X Y).homology p)

/-- The total Floer cohomology is nonzero exactly when one of its two parity components is. -/
theorem nontrivial_homCohomology_iff (X Y : O) :
    Nontrivial (C.HomCohomology X Y) ↔
      ∃ p, Nontrivial ((C.cohomologyGrading X Y).piece p) := by
  constructor
  · intro h
    by_contra! hEmpty
    let : ∀ p, Subsingleton ((C.cohomologyGrading X Y).piece p) := hEmpty
    exact (not_subsingleton_iff_nontrivial.mpr h)
      (DirectSum.decomposeLinearEquiv (C.cohomologyGrading X Y).piece).injective.subsingleton
  · rintro ⟨p, ⟨a, b, hab⟩⟩
    exact ⟨a.val, b.val, fun he ↦ hab (Subtype.ext he)⟩

/-- The two parity comparisons give a total Hom cohomology equivalence. -/
def totalHomCohomologyEquiv {R : Type u} [CommRing R] [Algebra K R] {w : R}
    (X Y : O) (U V : TauCeti.MatrixFactorization R w)
    (compare : ∀ p, (C.cohomologyGrading X Y).piece p ≃ₗ[K] periodicHomologyOver K U V p) :
    C.HomCohomology X Y ≃ₗ[K] ⨁ p : ZMod 2, periodicHomologyOver K U V p :=
  (DirectSum.decomposeLinearEquiv (C.cohomologyGrading X Y).piece).trans
    (DirectSum.congrLinearEquiv compare)

section FullFaithfulness

variable {R : Type u} [CommRing R] [Algebra K R] {w : R}
  {D : Type s} [Category.{u} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {E : Type t} [Category.{u} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [IsTriangulated E]

/-- The exact extension and compatible shifted Hom identifications transfer a generator
comparison in the two parities to the same linear comparison for all original objects. -/
def homologyComparison_of_splitGenerator
    (A : O) (inc : O → D) (F : D ⥤ E) [F.CommShift ℤ] [F.IsTriangulated]
    (L : O → TauCeti.MatrixFactorization R w)
    (compare : ∀ X Y p, (C.cohomologyGrading X Y).piece p →ₗ[K]
      periodicHomologyOver K (L X) (L Y) p)
    (sourceShift : ∀ X Y (n : ℤ), (C.cohomologyGrading X Y).piece (n : ZMod 2) ≃
      (inc X ⟶ (inc Y)⟦n⟧))
    (targetShift : ∀ X Y (n : ℤ), periodicHomologyOver K (L X) (L Y) (n : ZMod 2) ≃
      (F.obj (inc X) ⟶ F.obj ((inc Y)⟦n⟧)))
    (hComm : ∀ X Y (n : ℤ) x,
      F.map (sourceShift X Y n x) = targetShift X Y n (compare X Y (n : ZMod 2) x))
    (hA : (ObjectProperty.singleton (inc A)).IsClassicalTriangulatedGenerator)
    (hGen : ∀ p, Function.Bijective (compare A A p)) (X Y : O) (p : ZMod 2) :
    (C.cohomologyGrading X Y).piece p ≃ₗ[K] periodicHomologyOver K (L X) (L Y) p := by
  have hEq (P Q : O) (n : ℤ) :
      (F.map : (inc P ⟶ (inc Q)⟦n⟧) → _) =
        targetShift P Q n ∘ compare P Q (n : ZMod 2) ∘ (sourceShift P Q n).symm := by
    funext x
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hComm P Q n ((sourceShift P Q n).symm x)
  have hF := fullyFaithful_of_splitGenerator F (inc A) hA (fun n ↦ by
    rw [hEq]
    exact (targetShift A A n).bijective.comp
      ((hGen (n : ZMod 2)).comp (sourceShift A A n).symm.bijective))
  let ff := Classical.choice hF
  refine LinearEquiv.ofBijective (compare X Y p) ?_
  have hBij (n : ℤ) : Function.Bijective (compare X Y (n : ZMod 2)) := by
    have he : (compare X Y (n : ZMod 2) : _ → _) =
        (targetShift X Y n).symm ∘ ff.homEquiv ∘ sourceShift X Y n := by
      funext x
      change _ = (targetShift X Y n).symm (F.map (sourceShift X Y n x))
      rw [hComm, Equiv.symm_apply_apply]
    rw [he]
    exact (targetShift X Y n).symm.bijective.comp
      (ff.homEquiv.bijective.comp (sourceShift X Y n).bijective)
  fin_cases p
  · exact hBij 0
  · exact hBij 1

end FullFaithfulness

section Nonvanishing

variable {R : Type u} [CommRing R] [Algebra K R] [CharP R 2] [IsRegularLocalRing R] {w : R}

/-- Parity-wise Hom comparisons with finite matrix factorizations over a regular local ring
transfer nonorthogonality from the two nonzero self groups to a mixed Floer group. -/
theorem exists_nonzero_floer_of_periodicComparison
    (L : O → TauCeti.MatrixFactorization R w)
    (compare : ∀ X Y p, (C.cohomologyGrading X Y).piece p ≃ₗ[K]
      periodicHomologyOver K (L X) (L Y) p)
    (P Q : O)
    (hP : ∃ p, Nontrivial ((C.cohomologyGrading P P).piece p))
    (hQ : ∃ p, Nontrivial ((C.cohomologyGrading Q Q).piece p)) :
    ∃ p, Nontrivial ((C.cohomologyGrading P Q).piece p) := by
  let J := TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)
  have nonzero (X : O) (hX : ∃ p, Nontrivial ((C.cohomologyGrading X X).piece p)) :
      ¬ IsZero (J.quotientFunctor.obj (L X)) := by
    intro hz
    obtain ⟨p, hp⟩ := hX
    have h := MatrixFactorization.isZero_periodicHom_homology_of_isZero (Y := L X) hz p
    have hsub : Subsingleton ((MatrixFactorization.periodicHom (L X) (L X)).homology p) :=
      ModuleCat.subsingleton_of_isZero h
    let : Subsingleton (periodicHomologyOver K (L X) (L X) p) := hsub
    exact (not_subsingleton_iff_nontrivial.mpr hp) ((compare X X p).injective.subsingleton)
  obtain ⟨p, hp⟩ := MatrixFactorization.exists_nonzero_periodicHom_homology
    (nonzero P hP) (nonzero Q hQ)
  have h : Nontrivial (periodicHomologyOver K (L P) (L Q) p) := by
    change Nontrivial ((MatrixFactorization.periodicHom (L P) (L Q)).homology p)
    exact not_subsingleton_iff_nontrivial.mp (mt ModuleCat.isZero_iff_subsingleton.mpr hp)
  obtain ⟨a, b, hab⟩ := h
  exact ⟨p, ⟨(compare P Q p).symm a, (compare P Q p).symm b,
    (compare P Q p).symm.injective.ne hab⟩⟩

end Nonvanishing

section Equator

open EquatorJacobian

variable {ι : Type u} [Fintype ι] (roots : ι → Kˣ) (q : ι → K)

local notation "R" => Completion roots
local notation "w" => algebraMap (Laurent ι K) R (laurentPotential q)

/-- The nonorthogonality deduction for the completed Laurent potential of the equator,
using the checked regularity of the critical completion. -/
theorem exists_nonzero_floer_of_equatorComparison
    (L : O → TauCeti.MatrixFactorization R w)
    (compare : ∀ X Y p, (C.cohomologyGrading X Y).piece p ≃ₗ[K]
      periodicHomologyOver K (L X) (L Y) p)
    (P Q : O)
    (hP : ∃ p, Nontrivial ((C.cohomologyGrading P P).piece p))
    (hQ : ∃ p, Nontrivial ((C.cohomologyGrading Q Q).piece p)) :
    ∃ p, Nontrivial ((C.cohomologyGrading P Q).piece p) := by
  let : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
  exact exists_nonzero_floer_of_periodicComparison C L compare P Q hP hQ

/-- Over the equator completion, nonzero self-Floer groups imply nonzero mixed Floer
cohomology whenever the prescribed parity comparisons hold. -/
theorem nontrivial_floer_of_equatorComparison
    (L : O → TauCeti.MatrixFactorization R w)
    (compare : ∀ X Y p, (C.cohomologyGrading X Y).piece p ≃ₗ[K]
      periodicHomologyOver K (L X) (L Y) p)
    (P Q : O) (hP : Nontrivial (C.HomCohomology P P))
    (hQ : Nontrivial (C.HomCohomology Q Q)) : Nontrivial (C.HomCohomology P Q) :=
  (nontrivial_homCohomology_iff C P Q).2 <|
    exists_nonzero_floer_of_equatorComparison C roots q L compare P Q
      ((nontrivial_homCohomology_iff C P P).1 hP) ((nontrivial_homCohomology_iff C Q Q).1 hQ)

end Equator

end JainFirst
