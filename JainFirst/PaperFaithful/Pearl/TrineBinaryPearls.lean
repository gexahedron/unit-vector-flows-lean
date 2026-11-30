module

public import JainFirst.LaurentPearlBinary
public import JainFirst.PaperFaithful.Pearl.UnaryPearlComplex
public import JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.LocalPearlCounts
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.Evaluation

/-!
# The local trine calculation on ordinary Morse and mixed product data

Only finite unary and ordered binary moduli enter. The marked sweep and the
first incidence are classwise. The actual mixed Leibniz laws must be established
for these chosen fields before the collapse calculation applies.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Λ" => IntegralTrineRelativeSecondHomology
local notation "L" => TopCat.of TrineLevel

/-- Local Morse models and ordered products, retaining the actual finite-count carriers. -/
structure TrineMixedPearlData (A : Type) where
  left : A → A
  right : A → A
  unary : A → MapFamily (Fin 4) (Fin 4) Λ
  binary : A → MapFamily (Fin 4 × Fin 4) (Fin 4) Λ
  point : A → triangle
  markedCycle : A → Λ → TrineModTwoH₁

namespace TrineMixedPearlData

variable {A : Type} (D : TrineMixedPearlData A)
  (hu : ∀ a, (D.unary a).FiniteFibres) (hb : ∀ a, (D.binary a).FiniteFibres)
  {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

/-- The weighted Laurent count from the actual unary solutions of model `a`. -/
abbrev unaryLaurentCount (a : A) (i z : Fin 4) : k[T;T⁻¹] :=
  weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
    ((D.unary a).integralClassCount (hu a) i z)

/-- The weighted Laurent count of the ordered product having output model `a`. -/
abbrev binaryLaurentCount (a : A) (i j z : Fin 4) : k[T;T⁻¹] :=
  weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
    ((D.binary a).integralClassCount (hb a) (i, j) z)

/-- The solution-level indices, class comparisons and mixed binary boundary identities
on the chosen actual local moduli. The two product identities use the same
unary count each time a Morse model occurs. -/
structure Accepted : Prop where
  unaryIndex : ∀ a i z (u : (D.unary a).moduli i z),
    0 ≤ trineRelativeMaslov ((D.unary a).relClass i z u) ∧
    trinePearlDegree z + trineRelativeMaslov ((D.unary a).relClass i z u) = trinePearlDegree i + 1
  binaryIndex : ∀ a i j z (u : (D.binary a).moduli (i, j) z),
    0 ≤ trineRelativeMaslov ((D.binary a).relClass (i, j) z u) ∧
    trinePearlDegree z + trineRelativeMaslov ((D.binary a).relClass (i, j) z u) =
      trinePearlDegree i + trinePearlDegree j
  unaryPositive : ∀ a i z (u : (D.unary a).moduli i z),
    (D.unary a).relClass i z u = 0 ∨ 0 < trineRelativeMaslov ((D.unary a).relClass i z u)
  binaryPositive : ∀ a i j z (u : (D.binary a).moduli (i, j) z),
    (D.binary a).relClass (i, j) z u = 0 ∨ 0 < trineRelativeMaslov ((D.binary a).relClass (i, j) z u)
  morseParity : ∀ a i z, ((D.unary a).integralClassCount (hu a) i z).coeff 0 = 0
  markedSweep : ∀ a, TriangleMarkedCycleComparison (D.markedCycle a) (D.point a)
  firstIncidence : ∀ a B,
    (Nat.card {u : (D.unary a).moduli 1 0 // (D.unary a).relClass 1 0 u = B} : ZMod 2) =
      (L).singularKronecker (ZMod 2) 1 triangleDegreeOne (D.markedCycle a B)
  classicalSquare : ∀ a, ((D.binary a).integralClassCount (hb a) (1, 1) 2).coeff 0 = 1
  classicalCube : ∀ a, ((D.binary a).integralClassCount (hb a) (1, 2) 3).coeff 0 = 1
  leibnizSquare : ∀ a, CountedMixedBinaryLeibnizAt
    (D.unaryLaurentCount hu β (D.left a)) (D.unaryLaurentCount hu β (D.right a))
    (D.unaryLaurentCount hu β a) (D.binaryLaurentCount hb β a) 1 1
  leibnizCube : ∀ a, CountedMixedBinaryLeibnizAt
    (D.unaryLaurentCount hu β (D.left a)) (D.unaryLaurentCount hu β (D.right a))
    (D.unaryLaurentCount hu β a) (D.binaryLaurentCount hb β a) 1 2

private theorem exists_configuration {I J : Type} (M : MapFamily I J Λ) (f : M.FiniteFibres)
    (i : I) (z : J) (B : Λ) (h : (M.integralClassCount f i z).coeff B ≠ 0) :
    ∃ u : M.moduli i z, M.relClass i z u = B := by
  by_contra! hn
  let : IsEmpty {u : M.moduli i z // M.relClass i z u = B} := ⟨fun u ↦ hn u.val u.property⟩
  rw [M.integralClassCount_coeff] at h
  simp at h

private theorem exists_configuration_of_laurentCoeff {I J : Type}
    (M : MapFamily I J Λ) (f : M.FiniteFibres) (i : I) (z : J) (r : ℤ)
    (h : (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      (M.integralClassCount f i z)).coeff r ≠ 0) :
    ∃ u : M.moduli i z, trineMaslovExponent (M.relClass i z u) = r := by
  classical
  by_contra! hn
  apply h
  rw [weightedLaurentSpecialization_coeff, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro B hB
  obtain ⟨u, hu⟩ := exists_configuration M f i z B (Finsupp.mem_support_iff.mp hB)
  simp only [← hu, hn u, ite_false]

private theorem constantCoeff {I J : Type} (M : MapFamily I J Λ) (f : M.FiniteFibres)
    (i : I) (z : J)
    (hpos : ∀ u : M.moduli i z, M.relClass i z u = 0 ∨ 0 < trineRelativeMaslov (M.relClass i z u)) :
    (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      (M.integralClassCount f i z)).coeff 0 =
      ZMod.castHom (dvd_refl 2) k ((M.integralClassCount f i z).coeff 0) := by
  apply weightedLaurent_coeff_zero
  intro B hB hE
  obtain ⟨u, hu⟩ := exists_configuration M f i z B hB
  rcases hpos u with hzero | hpositive
  · exact hu.symm.trans hzero
  rw [hu, trineRelativeMaslov_eq_exponent, hE, mul_zero] at hpositive
  exact (lt_irrefl 0 hpositive).elim

variable (h : D.Accepted hu hb β)
  (hq : ∑ i, ((q i : k)⁻¹) = 0)

include h hq in
/-- The actual weighted first entry cancels by the marked-cycle comparison and
the trine character relation. -/
theorem unaryLaurentCount_first_eq_zero (a : A) :
    D.unaryLaurentCount hu β a 1 0 = 0 := by
  classical
  let p := D.point a
  let ev := V2.triangleSweepClass triangleProductStructure p
  have hcount : (D.unary a).integralClassCount (hu a) 1 0 =
      ∑ i : Fin 3, AddMonoidAlgebra.single (trineDiagonalBasis i)
        ((L).singularKronecker (ZMod 2) 1 triangleDegreeOne (ev i)) := by
    apply AddMonoidAlgebra.coeff_injective
    ext B
    rw [MapFamily.integralClassCount_coeff, h.firstIncidence]
    have he := h.markedSweep a B
    rw [he]
    simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hB : B = trineDiagonalBasis i
    · simp [hB, ev, p]
    · simp [hB, Ne.symm hB]
  change weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
    ((D.unary a).integralClassCount (hu a) 1 0) = 0
  rw [hcount, trineLaurent_map_sum_basis β,
    trine_weightedFirstDifferentialCoefficient_eq_zero _ (trineDiscWeight_sum_eq_zero hq β)
      _ (triangle_evaluationCounts_equal p) triangleDegreeOne triangleDegreeOne_ne_zero ev
      (V2.triangleSweepClass_eq triangleProductStructure p), AddMonoidAlgebra.single_zero]

include h hq in
/-- All weighted unary entries of each selected Morse model vanish. -/
theorem unaryLaurentCount_eq_zero :
    ∀ a i z, D.unaryLaurentCount hu β a i z = 0 := by
  refine trineLaurentUnary_eq_zero_of_mixedBinaryLeibniz D.left D.right
    (D.unaryLaurentCount hu β) (D.binaryLaurentCount hb β) ?_ ?_ ?_ ?_ ?_ ?_
    h.leibnizSquare h.leibnizCube
  · intro a i z r hn
    obtain ⟨u, hu'⟩ := exists_configuration_of_laurentCoeff β
      (D.unary a) (hu a) i z r hn
    obtain ⟨hNonneg, hDeg⟩ := h.unaryIndex a i z u
    rw [trineRelativeMaslov_eq_exponent, hu'] at hNonneg hDeg
    have hNonneg' : (0 : ℤ) ≤ 2 * r := hNonneg
    exact ⟨nonneg_of_mul_nonneg_right hNonneg' (by norm_num), hDeg⟩
  · intro a i j z r hn
    obtain ⟨u, hu'⟩ := exists_configuration_of_laurentCoeff β
      (D.binary a) (hb a) (i, j) z r hn
    obtain ⟨hNonneg, hDeg⟩ := h.binaryIndex a i j z u
    rw [trineRelativeMaslov_eq_exponent, hu'] at hNonneg hDeg
    have hNonneg' : (0 : ℤ) ≤ 2 * r := hNonneg
    exact ⟨nonneg_of_mul_nonneg_right hNonneg' (by norm_num), hDeg⟩
  · intro a i z
    change (weightedLaurentSpecialization _ _ ((D.unary a).integralClassCount _ i z)).coeff 0 = 0
    rw [constantCoeff β (D.unary a) (hu a) i z (h.unaryPositive a i z), h.morseParity, map_zero]
  · intro a
    simp [D.unaryLaurentCount_first_eq_zero hu hb β h hq a]
  · intro a
    change (weightedLaurentSpecialization _ _ ((D.binary a).integralClassCount _ (1, 1) 2)).coeff 0 ≠ 0
    rw [constantCoeff β (D.binary a) (hb a) (1, 1) 2 (h.binaryPositive a 1 1 2),
      h.classicalSquare, map_one]
    exact one_ne_zero
  · intro a
    change (weightedLaurentSpecialization _ _ ((D.binary a).integralClassCount _ (1, 2) 3)).coeff 0 ≠ 0
    rw [constantCoeff β (D.binary a) (hb a) (1, 2) 3 (h.binaryPositive a 1 2 3),
      h.classicalCube, map_one]
    exact one_ne_zero

include h hq in
theorem weightedUnaryCount_eq_zero (a : A) (i z : Fin 4) :
    weightedUnaryCount (D.unary a) (hu a) β.evaluate.toAddMonoidHom i z = 0 := by
  have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) 1)
    (D.unaryLaurentCount_eq_zero hu hb β h hq a i z)
  change LaurentPolynomial.eval₂ (RingHom.id k) 1
    (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      ((D.unary a).integralClassCount (hu a) i z)) = _ at he
  simpa only [← RingHom.comp_apply, evalOne_comp_weightedLaurentSpecialization, map_zero] using he

/-- The periodic complex of the specified actual unary count. -/
abbrev periodicComplex (a : A) : FloerTensor.PeriodicComplex k :=
  unaryPearlComplex (D.unary a) (hu a) β.evaluate.toAddMonoidHom
    (fun i ↦ (trinePearlDegree i : ZMod 2)) (D.weightedUnaryCount_eq_zero hu hb β h hq a)

theorem periodicComplex_even_nonzero (a : A) :
    Nontrivial ((D.periodicComplex hu hb β h hq a).homology 0) :=
  unaryPearlComplex_homology_nontrivial _ _ _ (fun i : Fin 4 ↦ (trinePearlDegree i : ZMod 2)) _
    (p := 0) 0 (by decide)

end TrineMixedPearlData

end JainFirst.PaperFaithful.Pearl
