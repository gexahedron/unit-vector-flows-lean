module

public import JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.Floer.ModuliCount
import all JainFirst.PSSComparison

/-!
# Counted PSS acceptance cannot be filled by empty map families

A nonzero pearl homology group forces both actual counted comparison maps to have
contributing configurations. This is a consequence of their six boundary equations,
not an extra nonemptiness condition. For an accepted trine family the source homology
is already proved nonzero, so the final specialization has no homology hypothesis.

These witnesses concern the presented count families. Native geometric realization
remains CE04/AD05; no supplied empty presentation is declared a geometric PSS model.
-/

public noncomputable section

open CategoryTheory HomologicalComplex TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

section Maps

variable {I J Λ R P F : Type} [AddCommMonoid Λ] [CommRing R] [Fintype J]
  [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F]

private theorem basedCount_eq_zero_of_empty (D : Pearl.MapFamily I J Λ)
    (hf : D.FiniteFibres) (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)
    (bP : Module.Basis I R P) (bF : Module.Basis J R F)
    (hempty : ∀ i j, IsEmpty (D.moduli i j)) : D.basedMap hf φ bP bF = 0 := by
  let (i : I) (j : J) := hempty i j
  apply bP.ext
  intro i
  apply bF.repr.injective
  ext j
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply, D.basedMap_entry]
  simp [modTwoClassCount]

end Maps

section Comparison

variable {R Λ : Type} [CommRing R] [AddCommMonoid Λ]
  {P F : CochainComplex (ModuleCat.{0} R) (ZMod 2)} {GP GF : ZMod 2 → Type}
  [∀ p, Fintype (GP p)] [∀ p, Fintype (GF p)]
  (D : Pearl.ComparisonData (Λ := Λ) P F GP GF) (hf : D.FiniteFibres)
  (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)

/-- CE04/AD05: nonzero source homology and the actual six counted PSS equations force
configurations in both forward and reverse families. No existence of configurations
or nonzero coefficient is an independent premise; empty families give zero chain maps. -/
theorem countedPSS_exists_forward_reverse (h : D.BoundaryAcceptance hf φ)
    (p : ZMod 2) [Nontrivial (P.homology p)] :
    (∃ r i j, Nonempty ((D.forward r).moduli i j)) ∧
      ∃ r i j, Nonempty ((D.reverse r).moduli i j) := by
  let S := D.homotopyEquiv hf φ h
  let e := (S.toHomologyIso p).toLinearEquiv
  have hforward : homologyMap S.hom p ≠ 0 := by
    intro hz
    obtain ⟨a, b, hab⟩ := exists_pair_ne (P.homology p)
    apply hab
    apply e.injective
    change homologyMap S.hom p a = homologyMap S.hom p b
    rw [hz]
    rfl
  have hreverse : homologyMap S.inv p ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := exists_ne (0 : P.homology p)
    obtain ⟨b, hb⟩ := e.symm.surjective a
    change homologyMap S.inv p b = a at hb
    rw [hz] at hb
    exact ha hb.symm
  constructor
  · by_contra hn
    have hempty (r : ZMod 2) (i : GP r) (j : GF r) :
        IsEmpty ((D.forward r).moduli i j) :=
      ⟨fun c ↦ hn ⟨r, i, j, ⟨c⟩⟩⟩
    have hz : S.hom = 0 := by
      apply HomologicalComplex.Hom.ext
      funext r
      apply ModuleCat.hom_ext
      exact basedCount_eq_zero_of_empty (D.forward r) (hf.1 r) φ
        (D.pearlBasis r) (D.chordBasis r) (hempty r)
    exact hforward (by rw [hz, homologyMap_zero])
  · by_contra hn
    have hempty (r : ZMod 2) (i : GF r) (j : GP r) :
        IsEmpty ((D.reverse r).moduli i j) :=
      ⟨fun c ↦ hn ⟨r, i, j, ⟨c⟩⟩⟩
    have hz : S.inv = 0 := by
      apply HomologicalComplex.Hom.ext
      funext r
      apply ModuleCat.hom_ext
      exact basedCount_eq_zero_of_empty (D.reverse r) (hf.2.1 r) φ
        (D.chordBasis r) (D.pearlBasis r) (hempty r)
    exact hreverse (by rw [hz, homologyMap_zero])

end Comparison

/-- CE04/AD04/AD05: an accepted actual-count trine presentation forces nonempty
forward and reverse PSS families. Source nonvanishing is derived from the local
weighted pearl calculation and is not an assumption of this specialization. -/
theorem trineCountedPSS_exists_forward_reverse
    (q : Fin 3 → Kˣ) (hq : ∑ i, ((q i : K)⁻¹) = 0)
    (T : Pearl.TriangleData) (hfinite : T.family.FiniteFibres) (p : triangle)
    (hT : Pearl.TriangleAccepted T hfinite p)
    {F : CochainComplex (ModuleCat.{0} K) (ZMod 2)} {GP GF : ZMod 2 → Type}
    [∀ r, Fintype (GP r)] [∀ r, Fintype (GF r)]
    (D : Pearl.ComparisonData (Λ := IntegralTrineRelativeSecondHomology)
      (Pearl.triangleComplex q hq T hfinite p hT) F GP GF)
    (hf : D.FiniteFibres)
    (φ : AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology →+* K)
    (h : D.BoundaryAcceptance hf φ) :
    (∃ r i j, Nonempty ((D.forward r).moduli i j)) ∧
      ∃ r i j, Nonempty ((D.reverse r).moduli i j) := by
  let := Pearl.triangle_even_nonzero_of_accepted q hq T hfinite p hT
  exact countedPSS_exists_forward_reverse D hf φ h 0

end JainFirst.PaperFaithful
