module

public import JainFirst.EquatorCompletion
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Flat base change for two-periodic cohomology

Over a flat algebra, extension of scalars of a two-periodic complex commutes with cohomology
in each parity. Termwise extension of scalars also preserves finite freeness. In particular
these comparisons apply to the critical completion of the Laurent coefficient ring.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace JainFirst

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Termwise extension of scalars of a two-periodic cochain complex. -/
abbrev periodicBaseChange :
    CochainComplex (ModuleCat.{u} A) (ZMod 2) ⥤ CochainComplex (ModuleCat.{u} B) (ZMod 2) :=
  (ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex (ComplexShape.up (ZMod 2))

/-- The base change of a finite free term of a periodic complex is again finite free. -/
theorem periodicBaseChange_finiteFree (C : CochainComplex (ModuleCat.{u} A) (ZMod 2))
    (p : ZMod 2) [Module.Free A (C.X p)] [Module.Finite A (C.X p)] :
    Module.Free B (((periodicBaseChange A B).obj C).X p) ∧
      Module.Finite B (((periodicBaseChange A B).obj C).X p) := by
  let e := (ModuleCat.extendScalarsAlgebraMapIso (S := B) (C.X p)).symm.toLinearEquiv
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

/-- Flat base change commutes with cohomology in each parity, including for finite free
complexes. The comparison is induced by termwise extension of scalars. -/
def periodicCohomologyBaseChangeIso [Module.Flat A B]
    (C : CochainComplex (ModuleCat.{u} A) (ZMod 2)) (p : ZMod 2) :
    ModuleCat.of B (B ⊗[A] C.homology p) ≅ ((periodicBaseChange A B).obj C).homology p :=
  (ModuleCat.extendScalarsAlgebraMapIso (C.homology p)).symm ≪≫
    ((C.sc p).mapHomologyIso (ModuleCat.extendScalars (algebraMap A B))).symm

/-- The periodic cohomology comparison commutes with the maps induced by cochain maps. -/
@[reassoc] theorem periodicCohomologyBaseChangeIso_naturality [Module.Flat A B]
    {C D : CochainComplex (ModuleCat.{u} A) (ZMod 2)} (f : C ⟶ D) (p : ZMod 2) :
    ModuleCat.ofHom ((HomologicalComplex.homologyMap f p).hom.baseChange B) ≫
        (periodicCohomologyBaseChangeIso A B D p).hom =
      (periodicCohomologyBaseChangeIso A B C p).hom ≫
        HomologicalComplex.homologyMap ((periodicBaseChange A B).map f) p := by
  simp only [periodicCohomologyBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc]
  congr 1
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ p).map f)
    (ModuleCat.extendScalars (algebraMap A B))

namespace EquatorJacobian

variable {K ι : Type*} [Field K] [Finite ι]

local notation "S" => Laurent ι K

/-- Completing the coefficients of a two-periodic Laurent complex extends its cohomology
from Laurent polynomials to the critical completion in both parities. -/
def completedPeriodicCohomologyIso (roots : ι → Kˣ)
    (C : CochainComplex (ModuleCat S) (ZMod 2)) (p : ZMod 2) :
    ModuleCat.of (Completion roots) (Completion roots ⊗[S] C.homology p) ≅
      ((periodicBaseChange S (Completion roots)).obj C).homology p :=
  periodicCohomologyBaseChangeIso S (Completion roots) C p

end EquatorJacobian

end JainFirst
