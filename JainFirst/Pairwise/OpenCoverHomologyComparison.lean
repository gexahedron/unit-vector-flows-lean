module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # Comparing actual maps on two-set open covers

A map between covered spaces induces an isomorphism on integral singular homology
when its actual restrictions to the two cover members and their intersection are
homotopy equivalences. The proof constructs the map of Mayer--Vietoris short exact
sequences of singular chain complexes and applies the homology sequence.

The hypotheses identify the forward maps of the supplied homotopy equivalences
with literal restrictions of the given continuous map. No homology surjectivity
or conclusion about the complete spaces is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Topology
open scoped ContinuousMap

namespace JainFirst.Pairwise.OpenCoverHomologyComparison

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {X Y : TopCat.{0}}

/-- The actual restriction of a map carrying one subset into another. -/
def restriction (f : X ⟶ Y) {U : Set X} {U' : Set Y}
    (hf : Set.MapsTo f U U') : C(U, U') :=
  ⟨hf.restrict, f.hom.continuous.restrict hf⟩

private theorem quasiIso_of_homotopyEquiv {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₕ B) :
    QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom e.toFun)) Zₘ) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact e.isIso_homologyMap Zₘ n

private theorem quasiIso_of_restrictions {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = Set.univ)
    (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
    (h₁ : QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (restriction f (hfU.inter_inter hfV)))) Zₘ))
    (h₂ : QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (restriction f hfU))) Zₘ))
    (h₃ : QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (restriction f hfV))) Zₘ)) :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ) := by
  let φ₁ := TopCat.toSSet.map (TopCat.ofHom (restriction f (hfU.inter_inter hfV)))
  let φ₂ := TopCat.toSSet.map (TopCat.ofHom (restriction f hfU))
  let φ₃ := TopCat.toSSet.map (TopCat.ofHom (restriction f hfV))
  have hf : ∀ i, Set.MapsTo f (![U, V] i) (![U', V'] (id i)) := by
    simp [Fin.forall_fin_two, hfU, hfV]
  let φ₄ := X.smallSingularSubcomplexMap ![U, V] ![U', V'] f id hf
  have ht : TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))) ≫ φ₂ =
      φ₁ ≫ TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V')))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hl : TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))) ≫ φ₃ =
      φ₁ ≫ TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U')))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hr : TopCat.toSmallSingularSubcomplex ![U, V]
        (Matrix.cons_val_zero U ![V]).superset ≫ φ₄ =
      φ₂ ≫ TopCat.toSmallSingularSubcomplex ![U', V']
        (Matrix.cons_val_zero U' ![V']).superset :=
    TopCat.toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ f id hf _ _ hfU
  have hb : TopCat.toSmallSingularSubcomplex ![U, V]
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset ≫ φ₄ =
      φ₃ ≫ TopCat.toSmallSingularSubcomplex ![U', V']
        ((Matrix.cons_val_one U' ![V']).trans (Matrix.cons_val_zero V' ![])).superset :=
    TopCat.toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ f id hf _ _ hfV
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V
  let sq' := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U' V'
  let ψ := SSet.mayerVietorisShortComplexMap Zₘ sq sq' ht hl hr hb
  have hψ₂ : QuasiIso ψ.τ₂ := by
    rw [SSet.mayerVietorisShortComplexMap_τ₂]
    exact HomologicalComplex.quasiIso_biprod_map _ _
  have hψ₃ : QuasiIso ψ.τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ ψ
      (SSet.shortExact_mayerVietorisShortComplex Zₘ sq)
      (SSet.shortExact_mayerVietorisShortComplex Zₘ sq')
      (by rwa [SSet.mayerVietorisShortComplexMap_τ₁]) hψ₂
  rw [SSet.mayerVietorisShortComplexMap_τ₃] at hψ₃
  have hX := TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι Zₘ ![U, V]
    (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV)
  have hY := TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι Zₘ ![U', V']
    (hU'.vecCons hV') ((U'.iUnion_vecCons_pair V').trans hUV')
  have hcomp : SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι Zₘ ≫
        SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ =
      SSet.chainComplexMap φ₄ Zₘ ≫
        SSet.chainComplexMap (Y.smallSingularSubcomplex ![U', V']).ι Zₘ := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun g => SSet.chainComplexMap g Zₘ)
      (TopCat.smallSingularSubcomplexMap_ι _ _ f id hf).symm
  have htotal : QuasiIso
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι Zₘ ≫
        SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ) := by
    rw [hcomp]
    exact quasiIso_comp (hφ := hψ₃) (hφ' := hY) _ _
  exact quasiIso_of_comp_left
    (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι Zₘ)
    (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ)

/-- An actual map whose restrictions to the cover members and their intersection
are homotopy equivalences is a quasi-isomorphism on integral singular chains. -/
theorem quasiIso_of_cover_homotopyEquivs {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = Set.univ)
    (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
    (eU : U ≃ₕ U') (eV : V ≃ₕ V') (eI : ↥(U ∩ V) ≃ₕ ↥(U' ∩ V'))
    (heU : eU.toFun = restriction f hfU) (heV : eV.toFun = restriction f hfV)
    (heI : eI.toFun = restriction f (hfU.inter_inter hfV)) :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ) := by
  apply quasiIso_of_restrictions hU hV hUV hU' hV' hUV' f hfU hfV
  · rw [← heI]
    exact quasiIso_of_homotopyEquiv eI
  · rw [← heU]
    exact quasiIso_of_homotopyEquiv eU
  · rw [← heV]
    exact quasiIso_of_homotopyEquiv eV

/-- Open-cover comparison in every degree, for the homology map induced by the
original map rather than by a separately chosen abstract equivalence. -/
theorem isIso_homologyMap_of_cover_homotopyEquivs {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = Set.univ)
    (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
    (eU : U ≃ₕ U') (eV : V ≃ₕ V') (eI : ↥(U ∩ V) ≃ₕ ↥(U' ∩ V'))
    (heU : eU.toFun = restriction f hfU) (heV : eV.toFun = restriction f hfV)
    (heI : eI.toFun = restriction f (hfU.inter_inter hfV)) (n : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f) Zₘ n) := by
  have h := quasiIso_of_cover_homotopyEquivs hU hV hUV hU' hV' hUV' f hfU hfV
    eU eV eI heU heV heI
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp
    ((quasiIso_iff _).mp h n)

/-- The cover criterion gives, in particular, a surjection on integral H₁. -/
theorem homologyOne_surjective_of_cover_homotopyEquivs {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = Set.univ)
    (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
    (eU : U ≃ₕ U') (eV : V ≃ₕ V') (eI : ↥(U ∩ V) ≃ₕ ↥(U' ∩ V'))
    (heU : eU.toFun = restriction f hfU) (heV : eV.toFun = restriction f hfV)
    (heI : eI.toFun = restriction f (hfU.inter_inter hfV)) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1 f.hom) := by
  have := isIso_homologyMap_of_cover_homotopyEquivs hU hV hUV hU' hV' hUV' f hfU hfV
    eU eV eI heU heV heI 1
  exact ConcreteCategory.bijective_of_isIso (SSet.homologyMap (TopCat.toSSet.map f) Zₘ 1) |>.2

end JainFirst.Pairwise.OpenCoverHomologyComparison
