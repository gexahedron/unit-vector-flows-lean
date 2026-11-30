module

public import JainFirst.Unconditional.OrdinaryPearl.TrineOrdinaryHilbertReduction
import all JainFirst.LocalPearlCounts
import all JainFirst.PaperFaithful.Pearl.Evaluation

/-!
# The unit of the actual ordinary trine pearl count survives

Gate 6 needs one surviving even class of the actual ordinary trine pearl count: an even cycle
`c` and a functional `λ` with `d c = 0`, `λ ∘ d = 0` and `λ c = 1`. We use the minimum
generator `0` (the unit of `H*(SO(3); K)`) and the coefficient at `0`.

For one unary family `M` with the solution index, integral positivity and zero-class Morse
parity, its weighted count satisfies:

* the row of `0` vanishes (`unitRow_eq_zero`): by index and positivity only the class-zero
  pure flow to generator `1` can occur, and its mod-two count is zero;
* the column of `0` vanishes at the even generators by index (`unitColumn_even_eq_zero`), at the
  degree-one generator by the classwise marked sweep, first incidence and the trine weight
  relation (`unitColumn_one_eq_zero`); the single remaining entry is the Maslov-four slot
  `(3,0)`.

`unit_survives_of_top` therefore reduces the surviving class to the one weighted count
`w(3,0) = 0`. For the actual ordinary data on the Hilbert ball every other input is proved,
uniformly in the admissible weight triple (`exists_hilbertBall_unit_survives_of_top`). The
Maslov-four entry follows from the two retained Leibniz identities
(`top_eq_zero_of_residual`), or from any direct computation of that entry.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators ContDiff LaurentPolynomial Manifold

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful JainFirst.PaperFaithful.Pearl JainFirst.PaperFaithful.Pearl2
open JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => IntegralTrineRelativeSecondHomology
local notation "L" => TopCat.of TrineLevel

section Counted

variable {k : Type} [Field k]

/-- The counted pearl map of a unary count matrix: `e_i ↦ ∑_z count i z • e_z`, the same
convention as `unaryCountDifferential`. -/
@[expose] def countedPearlMap (count : Fin 4 → Fin 4 → k) : (Fin 4 →₀ k) →ₗ[k] (Fin 4 →₀ k) :=
  Finsupp.linearCombination k (fun i ↦ Finsupp.equivFunOnFinite.symm (count i))

theorem countedPearlMap_single (count : Fin 4 → Fin 4 → k) (i z : Fin 4) :
    countedPearlMap count (Finsupp.single i 1) z = count i z := by
  simp [countedPearlMap, Finsupp.linearCombination_single]

/-- **Surviving even class.** If the row and the column of the minimum vanish, the minimum
generator (degree `0`) is a cycle, the coefficient at the minimum kills the image, and it takes
the value one on the minimum. -/
theorem unitClass_survives (count : Fin 4 → Fin 4 → k) (hrow : ∀ z, count 0 z = 0)
    (hcol : ∀ i, count i 0 = 0) :
    countedPearlMap count (Finsupp.single 0 1) = 0 ∧
      (∀ x, countedPearlMap count x 0 = 0) ∧ (Finsupp.single (0 : Fin 4) (1 : k)) 0 = 1 := by
  refine ⟨?_, ?_, by simp⟩
  · ext z
    rw [countedPearlMap_single, hrow]
    rfl
  · intro x
    rw [countedPearlMap, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [hcol]

end Counted

section Family

variable (M : MapFamily (Fin 4) (Fin 4) Λ) (hf : M.FiniteFibres)

/-- The solution index of a unary family (the clause `UnaryIndex` for one model). -/
def UnaryFamilyIndex : Prop :=
  ∀ i z (u : M.moduli i z), 0 ≤ trineRelativeMaslov (M.relClass i z u) ∧
    trinePearlDegree z + trineRelativeMaslov (M.relClass i z u) = trinePearlDegree i + 1

/-- Integral positivity of a unary family. -/
def UnaryFamilyPositive : Prop :=
  ∀ i z (u : M.moduli i z), M.relClass i z u = 0 ∨ 0 < trineRelativeMaslov (M.relClass i z u)

private theorem count_eq_zero_of_forall_coeff (i z : Fin 4)
    (h : ∀ B, (M.integralClassCount hf i z).coeff B = 0) : M.integralClassCount hf i z = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext B
  exact h B

/-- The row of the minimum is zero already in the integral class count. -/
theorem unitRow_eq_zero (hIndex : UnaryFamilyIndex M) (hpos : UnaryFamilyPositive M)
    (hparity : ∀ i z, (M.integralClassCount hf i z).coeff 0 = 0) (z : Fin 4) :
    M.integralClassCount hf 0 z = 0 := by
  refine count_eq_zero_of_forall_coeff M hf 0 z fun B ↦ ?_
  by_cases hB : B = 0
  · subst hB
    exact hparity 0 z
  rw [MapFamily.integralClassCount_coeff]
  let : IsEmpty {u : M.moduli 0 z // M.relClass 0 z u = B} := ⟨fun u ↦ by
    obtain ⟨hn, hd⟩ := hIndex 0 z u.val
    rw [trineRelativeMaslov_eq_exponent] at hn hd
    have hn' : (0 : ℤ) ≤ 2 * trineMaslovExponent (M.relClass 0 z u.val) := hn
    have hd' : (z.val : ℤ) + 2 * trineMaslovExponent (M.relClass 0 z u.val) = 0 + 1 := hd
    have hE : trineMaslovExponent (M.relClass 0 z u.val) = 0 := by omega
    rcases hpos 0 z u.val with h0 | hlt
    · exact hB (u.property.symm.trans h0)
    · rw [trineRelativeMaslov_eq_exponent, hE] at hlt
      simp at hlt⟩
  simp

/-- The even entries of the column of the minimum vanish by index. -/
theorem unitColumn_even_eq_zero (hIndex : UnaryFamilyIndex M) (i : Fin 4)
    (hi : Even i.val) : M.integralClassCount hf i 0 = 0 := by
  refine count_eq_zero_of_forall_coeff M hf i 0 fun B ↦ ?_
  rw [MapFamily.integralClassCount_coeff]
  let : IsEmpty {u : M.moduli i 0 // M.relClass i 0 u = B} := ⟨fun u ↦ by
    obtain ⟨_, hd⟩ := hIndex i 0 u.val
    rw [trineRelativeMaslov_eq_exponent] at hd
    have hd' : (0 : ℤ) + 2 * trineMaslovExponent (M.relClass i 0 u.val) = (i.val : ℤ) + 1 := hd
    obtain ⟨r, hr⟩ := hi
    omega⟩
  simp

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

/-- The degree-one entry of the column of the minimum: the classwise marked sweep, first
incidence and the weight relation make its weighted count vanish. -/
theorem unitColumn_one_eq_zero (hq : ∑ i, ((q i : k)⁻¹) = 0) (p : triangle)
    (cycle : Λ → TrineModTwoH₁) (hsweep : TriangleMarkedCycleComparison cycle p)
    (hfirst : ∀ B, (Nat.card {u : M.moduli 1 0 // M.relClass 1 0 u = B} : ZMod 2) =
      (L).singularKronecker (ZMod 2) 1 triangleDegreeOne (cycle B)) :
    weightedUnaryCount M hf β.evaluate.toAddMonoidHom 1 0 = 0 := by
  classical
  let ev := V2.triangleSweepClass triangleProductStructure p
  have hcount : M.integralClassCount hf 1 0 =
      ∑ i : Fin 3, AddMonoidAlgebra.single (trineDiagonalBasis i)
        ((L).singularKronecker (ZMod 2) 1 triangleDegreeOne (ev i)) := by
    apply AddMonoidAlgebra.coeff_injective
    ext B
    rw [MapFamily.integralClassCount_coeff, hfirst, hsweep B]
    simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hB : B = trineDiagonalBasis i
    · simp [hB, ev]
    · simp [hB, Ne.symm hB]
  have hL : weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      (M.integralClassCount hf 1 0) = 0 := by
    rw [hcount, trineLaurent_map_sum_basis β,
      trine_weightedFirstDifferentialCoefficient_eq_zero _ (trineDiscWeight_sum_eq_zero hq β)
        _ (triangle_evaluationCounts_equal p) triangleDegreeOne triangleDegreeOne_ne_zero ev
        (V2.triangleSweepClass_eq triangleProductStructure p), AddMonoidAlgebra.single_zero]
  have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) 1) hL
  change LaurentPolynomial.eval₂ (RingHom.id k) 1
    (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      (M.integralClassCount hf 1 0)) = _ at he
  simpa only [← RingHom.comp_apply, evalOne_comp_weightedLaurentSpecialization, map_zero]
    using he

/-- **The unit survives** once the single Maslov-four entry `(3,0)` vanishes. -/
theorem unit_survives_of_top (hq : ∑ i, ((q i : k)⁻¹) = 0) (hIndex : UnaryFamilyIndex M)
    (hpos : UnaryFamilyPositive M)
    (hparity : ∀ i z, (M.integralClassCount hf i z).coeff 0 = 0) (p : triangle)
    (cycle : Λ → TrineModTwoH₁) (hsweep : TriangleMarkedCycleComparison cycle p)
    (hfirst : ∀ B, (Nat.card {u : M.moduli 1 0 // M.relClass 1 0 u = B} : ZMod 2) =
      (L).singularKronecker (ZMod 2) 1 triangleDegreeOne (cycle B))
    (hTop : weightedUnaryCount M hf β.evaluate.toAddMonoidHom 3 0 = 0) :
    (∀ z, weightedUnaryCount M hf β.evaluate.toAddMonoidHom 0 z = 0) ∧
      ∀ i, weightedUnaryCount M hf β.evaluate.toAddMonoidHom i 0 = 0 := by
  refine ⟨fun z ↦ ?_, fun i ↦ ?_⟩
  · change weightSpecialization _ (M.integralClassCount hf 0 z) = 0
    rw [unitRow_eq_zero M hf hIndex hpos hparity z, map_zero]
  · fin_cases i
    · change weightSpecialization _ (M.integralClassCount hf 0 0) = 0
      rw [unitColumn_even_eq_zero M hf hIndex 0 (by decide), map_zero]
    · exact unitColumn_one_eq_zero M hf β hq p cycle hsweep hfirst
    · change weightSpecialization _ (M.integralClassCount hf 2 0) = 0
      rw [unitColumn_even_eq_zero M hf hIndex 2 (by decide), map_zero]
    · exact hTop

end Family

section Ordinary

local notation "Jₜ" => SmoothAlmostComplexStructure triangleModel TrineProduct

/-- **Uniform in the weight triple.** One compatible Hilbert family through the product
structure, one frame triple and one parameter ball such that, for every admissible weight
triple, every structure of the ball and every model, the actual ordinary unary count of that
model has a surviving unit as soon as its fibres are finite and its Maslov-four entry vanishes. -/
theorem exists_hilbertBall_unit_survives_of_top (ε : ℝ) (hε : 0 < ε) :
    ∃ F : ContMDiffAlmostComplexStructureFamily triangleModel TrineProduct
        𝓘(ℝ, JainFirst.Analysis.HilbertParameters) JainFirst.Analysis.HilbertParameters ⊤,
      F.freezeSmooth 0 = triangleProductStructure ∧
      (∀ v, trineProductForm.Compatible (F.freezeSmooth v)) ∧
      ∃ t ∈ Ioo 0 ε, ∃ h : OrdinaryMorse.IndependentFrames t, ∃ δ > 0,
        ∀ (qK : Fin 3 → Kˣ) (hq : ∑ i, ((qK i : K)⁻¹) = 0),
        ∀ v ∈ ball (0 : JainFirst.Analysis.HilbertParameters) δ, ∀ a : Fin 3,
        ∀ hu : (OrdinaryUnary.ordinaryUnaryFamily (F.freezeSmooth v)
            (OrdinaryMorse.frameModels t h a)).FiniteFibres,
          weightedUnaryCount (OrdinaryUnary.ordinaryUnaryFamily (F.freezeSmooth v)
            (OrdinaryMorse.frameModels t h a)) hu
              (localTrineLift qK hq).evaluate.toAddMonoidHom 3 0 = 0 →
          (∀ z, weightedUnaryCount (OrdinaryUnary.ordinaryUnaryFamily (F.freezeSmooth v)
            (OrdinaryMorse.frameModels t h a)) hu
              (localTrineLift qK hq).evaluate.toAddMonoidHom 0 z = 0) ∧
          ∀ i, weightedUnaryCount (OrdinaryUnary.ordinaryUnaryFamily (F.freezeSmooth v)
            (OrdinaryMorse.frameModels t h a)) hu
              (localTrineLift qK hq).evaluate.toAddMonoidHom i 0 = 0 := by
  obtain ⟨_, _, F, _, _, hF₀, hF, _, t, ht, h, δ, hδ, _, _, hfirst⟩ :=
    OrdinaryUnary.exists_trineOrdinaryHilbert_firstIncidence ε hε
  refine ⟨F, hF₀, hF, t, ht, h, δ, hδ, ?_⟩
  intro qK hq v hv a hu hTop
  have hJ := (hF v).tames
  exact unit_survives_of_top _ hu (localTrineLift qK hq) hq
    (fun i z u ↦ OrdinaryUnary.ordinaryUnary_index _ hJ i z u)
    (fun i z u ↦ OrdinaryUnary.ordinaryUnary_positive _ hJ i z u)
    (OrdinaryUnary.ordinaryUnary_morseParity hJ _ hu) _ _
    (triangleMarkedCycleComparison_secondEvaluationCycle _)
    (fun B ↦ (hfirst a).2.2 v hv B) hTop

/-- The Maslov-four entry follows from the residual inputs of the low-binary route (the two
retained Leibniz identities, finiteness and first incidence). -/
theorem top_eq_zero_of_residual {J : Jₜ} {qK : Fin 3 → Kˣ} (hq : ∑ i, ((qK i : K)⁻¹) = 0)
    (hJ : trineProductForm.Tames J) (t : ℝ) (h : OrdinaryMorse.IndependentFrames t)
    (hu : ∀ a, ((ordinaryTrineData J (OrdinaryMorse.frameModels t h)).unary a).FiniteFibres)
    (hf : (ordinaryTrineData J (OrdinaryMorse.frameModels t h)).LowBinaryFinite)
    (hres : OrdinaryTrineResidual J (OrdinaryMorse.frameModels t h) hu hf (localTrineLift qK hq))
    (a : Fin 3) :
    weightedUnaryCount ((ordinaryTrineData J (OrdinaryMorse.frameModels t h)).unary a) (hu a)
      (localTrineLift qK hq).evaluate.toAddMonoidHom 3 0 = 0 :=
  TrineMixedPearlData.weightedUnaryCount_eq_zero_of_lowBinary _ hu hf (localTrineLift qK hq)
    (lowBinaryAccepted_of_residual (localTrineLift qK hq) hJ t h hu hf hres) hq a 3 0

end Ordinary

end JainFirst.Unconditional.OrdinaryPearl
