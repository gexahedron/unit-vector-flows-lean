module

public import JainFirst.PaperFaithful.Pearl.FiniteCounts
public import JainFirst.PaperFaithful.PearlSteps
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.LocalPearlCounts
import all JainFirst.TrineCupCube
import all JainFirst.LaurentPearl
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

/-!
# Classical terms before relative-character specialization

LI02 identifies the zero-class pearly structures with Morse structures. AD04 must
check that the configurations of Maslov zero have class zero. Monotonicity gives zero
area; the actual disc-energy argument must then show there are no nonconstant disc
components. It is not legitimate to identify Maslov zero with class zero for arbitrary
relative classes: the trine character is nontrivial on the Maslov kernel.

From these precise configuration-level conditions, the classical terms are independent
of the relative character. The zero Morse differential and the cup-product comparison
are required only on the zero-class counts, rather than after weighted specialization.
The singular-cohomology basis and nonzero degree-one class are constructed here from
the integrated RP3 computation.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory TauCeti
open JainFirst.Floer
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- AD04, adaptation. Exponent-zero terms in the actual count are in class zero. This
condition is imposed only on the support of a count, not on every relative class. -/
def ZeroExponentSupport {Λ : Type} [AddCommMonoid Λ]
    (exponent : Λ →+ ℤ) (a : AddMonoidAlgebra (ZMod 2) Λ) : Prop :=
  ∀ B, a.coeff B ≠ 0 → exponent B = 0 → B = 0

/-- LI03/AD04, adaptation. The constant Laurent coefficient is the original zero-class
count when the support condition has been established. It is independent of twisting. -/
theorem weightedLaurent_coeff_zero {Λ k : Type} [AddCommMonoid Λ]
    [Field k] [CharP k 2] (w : Λ →+ Additive kˣ) (exponent : Λ →+ ℤ)
    (a : AddMonoidAlgebra (ZMod 2) Λ) (h : ZeroExponentSupport exponent a) :
    (FloerCountData.weightedLaurentSpecialization w exponent a).coeff 0 =
      ZMod.castHom (dvd_refl 2) k (a.coeff 0) := by
  classical
  rw [FloerCountData.weightedLaurentSpecialization_coeff, Finsupp.sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro B hB hne
    have hB' : a.coeff B ≠ 0 := Finsupp.mem_support_iff.mp hB
    have he : exponent B ≠ 0 := fun he ↦ hne (h B hB' he)
    simp only [he, ite_false]
  · intro hn
    have hz : a.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hn
    simp [hz]

namespace OperationFamily

variable {I Λ : Type} (D : OperationFamily I Λ) [AddCommMonoid Λ]

/-- LI02/AD04, adaptation. The full relative class of a pearly configuration is either
zero or has positive Maslov index. The geometric proof uses the sum of the actual
nonconstant-disc energies; it does not follow from the Maslov homomorphism alone. -/
def PositiveClasses (maslov : Λ →+ ℤ) : Prop :=
  ∀ n x z (u : D.moduli n x z), D.relClass n x z u = 0 ∨
    0 < maslov (D.relClass n x z u)

/-- AD04, adaptation. Positivity on configurations gives the support condition needed
for the classical-term calculation. Class refinement is kept until this step is proved. -/
theorem zeroExponentSupport_of_positiveClasses (hf : D.FiniteFibres)
    (maslov : Λ →+ ℤ) (exponent : Λ →+ ℤ) (N : ℤ)
    (hmaslov : ∀ B, maslov B = N * exponent B) (hpos : D.PositiveClasses maslov)
    {n : ℕ} (x : Fin n → I) (z : I) :
    ZeroExponentSupport exponent ((D.counts hf).singleCoeff x z) := by
  intro B hB he
  obtain ⟨u, hu⟩ := D.exists_configuration_of_coefficient_ne_zero hf hB
  rcases hpos n x z u with hz | hp
  · exact hu.symm.trans hz
  · rw [hu, hmaslov, he, mul_zero] at hp
    exact (lt_irrefl 0 hp).elim

end OperationFamily

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

private def spanningClassEquiv {M : Type} [AddCommGroup M] [Module k M]
    (u : M) (hu : u ≠ 0) (hs : ∀ b : M, ∃ c : k, c • u = b) : k ≃ₗ[k] M :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k M u) ⟨by
    intro a b h
    change a • u = b • u at h
    have hz : (a - b) • u = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hu), hs⟩

omit [CharP k 2] [IsAlgClosed k] in
private theorem spanningClass_ne_zero {M : Type} [AddCommGroup M] [Module k M]
    [Nontrivial M] (u : M) (hs : ∀ b : M, ∃ c : k, c • u = b) : u ≠ 0 := by
  intro hu
  obtain ⟨b, hb⟩ := exists_ne (0 : M)
  obtain ⟨c, hc⟩ := hs b
  exact hb (hc.symm.trans (by rw [hu, smul_zero]))

/-- LI02/AD04, adaptation. The RP3 bases use the unit and powers of one common
degree-one generator. Thus the positive-degree bases are not chosen independently.
Their construction uses the integrated cup-generation theorem, not a pearl assumption. -/
def trineCohomologyBasis (i : Fin 4) :
    k ≃ₗ[k] SingularCohomologyOver k (TopCat.of TrineLevel) i.val := by
  let w := Classical.choose (trine_singularCohomology_generated_in_positive_degrees k)
  have hw := Classical.choose_spec (trine_singularCohomology_generated_in_positive_degrees k)
  let sq := (TopCat.of TrineLevel).singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl w w
  let cb := (TopCat.of TrineLevel).singularCup k (λ_ _).inv (λ_ _).hom 1 2 3 rfl w sq
  have hd (j : Fin 4) :
      Module.finrank k (SingularCohomologyOver k (TopCat.of TrineLevel) j.val) = 1 :=
    (finrank_singularCohomology_of_realProjectiveThree trineHomeomorphRealProjectiveThree
      (CharP.cast_eq_zero k 2) j.val).trans (ite_eq_left (by omega))
  let : Nontrivial (SingularCohomologyOver k (TopCat.of TrineLevel) 1) :=
    Module.nontrivial_of_finrank_eq_succ (hd 1)
  let : Nontrivial (SingularCohomologyOver k (TopCat.of TrineLevel) 2) :=
    Module.nontrivial_of_finrank_eq_succ (hd 2)
  let : Nontrivial (SingularCohomologyOver k (TopCat.of TrineLevel) 3) :=
    Module.nontrivial_of_finrank_eq_succ (hd 3)
  have h1 : ∀ b, ∃ c : k, c • w = b := hw.1
  have h2 : ∀ b, ∃ c : k, c • sq = b := hw.2.1
  have h3 : ∀ b, ∃ c : k, c • cb = b := hw.2.2
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (singularCohomologyZeroEvalEquiv
      (X := TopCat.of TrineLevel) (k := k) (Classical.choice inferInstance)).symm
  · refine Fin.cases ?_ (fun l ↦ ?_) j
    · exact spanningClassEquiv w (spanningClass_ne_zero w h1) h1
    · refine Fin.cases ?_ (fun t ↦ ?_) l
      · exact spanningClassEquiv sq (spanningClass_ne_zero sq h2) h2
      · have ht : t = 0 := Subsingleton.elim _ _
        subst t
        exact spanningClassEquiv cb (spanningClass_ne_zero cb h3) h3

/-- LI02, literature. The degree-one mod-two cohomology used by the boundary pairing
is nonzero; its existence is part of the checked RP3 topology. -/
theorem exists_trine_degreeOne_ne_zero :
    ∃ a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1, a ≠ 0 := by
  let : Nontrivial (SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) :=
    Module.nontrivial_of_finrank_eq_succ
      ((finrank_singularCohomology_of_realProjectiveThree trineHomeomorphRealProjectiveThree
        (CharP.cast_eq_zero (ZMod 2) 2) 1).trans (ite_eq_left (by decide)))
  exact exists_ne 0

variable {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
  (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology) (hf : D.FiniteFibres)
  (hpos : D.PositiveClasses trineRelativeMaslov.hom.toAddMonoidHom)

/-- LI02/AD04, adaptation. Parity-zero classical Morse counts before weighting.
Identification with actual perfect Morse trajectories is the source-realization obligation. -/
def TrineMorseParity : Prop :=
  ∀ i z, ((D.counts hf).singleCoeff ![i] z).coeff 0 = 0

/-- LI02/AD04, adaptation. The zero-class count for the actual binary operation equals
the ordinary cup coefficient in the specified singular-cohomology basis. -/
def TrineCupAtZeroClass
    (basis : ∀ i : Fin 4, k ≃ₗ[k] SingularCohomologyOver k (TopCat.of TrineLevel) i.val) :
    Prop :=
  ∀ (i j z : Fin 4) (h : i.val + j.val = z.val),
    basis z (ZMod.castHom (dvd_refl 2) k
      (((D.counts hf).singleCoeff ![i, j] z).coeff 0)) =
        (TopCat.of TrineLevel).singularCup k (λ_ _).inv (λ_ _).hom
          i.val j.val z.val h (basis i 1) (basis j 1)

include hpos in
/-- AD04, adaptation. The positive-class pearl model inherits the perfect classical
Morse differential after every relative-character specialization. -/
theorem triangleClassicalMorse_of_zeroClass (hM : TrineMorseParity D hf) :
    TriangleClassicalMorse β (D.counts hf) := by
  intro i z
  change (FloerCountData.weightedLaurentSpecialization β.evaluate.toAddMonoidHom
    trineMaslovExponent ((D.counts hf).singleCoeff ![i] z)).coeff 0 = 0
  rw [weightedLaurent_coeff_zero _ _ _
    (D.zeroExponentSupport_of_positiveClasses hf _ trineMaslovExponent 2
      trineRelativeMaslov_eq_exponent hpos _ _), hM i z, map_zero]

include hpos in
/-- AD04, adaptation. The source's zero-class cup-product identification supplies the
weighted classical-product hypothesis, without asking for it again at each relative lift. -/
theorem triangleClassicalCup_of_zeroClass
    (basis : ∀ i : Fin 4, k ≃ₗ[k] SingularCohomologyOver k (TopCat.of TrineLevel) i.val)
    (hCup : TrineCupAtZeroClass D hf basis) : TriangleClassicalCup β (D.counts hf) basis := by
  intro i j z h
  change basis z ((FloerCountData.weightedLaurentSpecialization β.evaluate.toAddMonoidHom
    trineMaslovExponent ((D.counts hf).singleCoeff ![i, j] z)).coeff 0) = _
  rw [weightedLaurent_coeff_zero _ _ _
    (D.zeroExponentSupport_of_positiveClasses hf _ trineMaslovExponent 2
      trineRelativeMaslov_eq_exponent hpos _ _)]
  exact hCup i j z h

end JainFirst.PaperFaithful.Pearl
