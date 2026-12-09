module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.BaseModel

/-!
# Every base pair of the selected rank is invertible on an interval around `δ⋆` (node `cap-degree`, C3/C4 input)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11: the strip `Z` from the end pair
`c` to the base pair `(J Λ, Λ)` enters Floer's strip index theorem (Seidel Lemma 11.9), whose end hypothesis is the
invertibility of both constant end models on an interval `|ν| < ε` with `δ⋆ < ε` (both signs of the weight). For the
selected end model this is `selectedEndModel_invertible_interval`; for the base pair it is clause (j) of
`HeightWeightFacts` (`selectedWeight_standardBase`, the standard base pair `(i ℝ^r, ℝ^r)` of `ℂ^r`, `r = |Dart E|`),
carried to every base pair of real dimension `2 r` by `pairOperator_base_isInvertible_iff_base` (all base pairs of the
same rank are the standard diagonal pair).

* `standardBaseForm_compatible`, `standardBaseReal_isLagrangian`: the standard base pair is a base pair;
* **`selectedBase_invertible_interval`**: `∃ ε > δ⋆, ∀ ν, |ν| < ε → (pairOperator J (Λ.map J) Λ ν).IsInvertible` for
  every compatible `(Ω, J)` on a space of real dimension `2 · |Dart E|` and every `Ω`-Lagrangian `Λ`.
-/

public noncomputable section

open Complex Function Module Set TauCeti
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The standard area form of `ℂ^r` is compatible with multiplication by `i`. -/
theorem standardBaseForm_compatible (r : ℕ) :
    (standardBaseForm r).Compatible (AlmostComplexStructure.ofComplexModule (Fin r → ℂ)) := by
  have hJ (x : Fin r → ℂ) (j : Fin r) :
      ((AlmostComplexStructure.ofComplexModule (Fin r → ℂ)) x j).re = -(x j).im ∧
        ((AlmostComplexStructure.ofComplexModule (Fin r → ℂ)) x j).im = (x j).re := by
    simp [AlmostComplexStructure.ofComplexModule_apply, Complex.mul_re, Complex.mul_im]
  have hinv : (standardBaseForm r).Invariant (AlmostComplexStructure.ofComplexModule (Fin r → ℂ)) :=
    (SymplecticForm.invariant_iff _ _).mpr fun x y ↦ by
      rw [standardBaseForm_apply, standardBaseForm_apply, standardBaseBilin_apply, standardBaseBilin_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hJ x j).1, (hJ x j).2, (hJ y j).1, (hJ y j).2]
      ring
  exact SymplecticForm.Compatible.of_tames hinv (SymplecticForm.tames_ofTames _ _)

/-- The real locus `ℝ^r ⊂ ℂ^r` is Lagrangian for the standard area form. -/
theorem standardBaseReal_isLagrangian (r : ℕ) : (standardBaseForm r).IsLagrangian (standardBaseReal r) := by
  let Lr : (Fin r → ℝ) →L[ℝ] (Fin r → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  have hinjL : Function.Injective Lr := Function.Injective.piMap fun _ ↦ Complex.ofReal_injective
  have hi : (standardBaseForm r).IsIsotropic (standardBaseReal r) := by
    rw [SymplecticForm.isIsotropic_iff]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [standardBaseForm_apply, standardBaseBilin_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp
  refine hi.isLagrangian_of_finrank ?_
  change 2 * Module.finrank ℝ (LinearMap.range Lr.toLinearMap) = _
  rw [LinearMap.finrank_range_of_inj hinjL]
  simp [Module.finrank_pi_fintype, Nat.mul_comm]

/-- The standard base operator is the base pair operator of `(ℂ^r, i, ℝ^r)`. -/
theorem standardBaseOperator_eq_pairOperator (r : ℕ) (ν : ℝ) :
    standardBaseOperator r ν =
      pairOperator (AlmostComplexStructure.ofComplexModule (Fin r → ℂ))
        ((standardBaseReal r).map (AlmostComplexStructure.ofComplexModule (Fin r → ℂ)).toLinearMap)
        (standardBaseReal r) ν :=
  rfl

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg]

/-- **Every base pair of the selected rank is invertible on an interval around the selected weight** (both signs):
clause (j) of `HeightWeightFacts` (`selectedWeight_standardBase`) for the standard base pair of `ℂ^{|Dart E|}`,
carried to `(J Λ, Λ)` by `pairOperator_base_isInvertible_iff_base`. This is the end hypothesis of Floer's strip index
theorem at the base end of the strip `Z` (Seidel, proof of Lemma 11.11). -/
theorem selectedBase_invertible_interval (G : Graph Vg Eg) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ : Submodule ℝ V}
    (hJ : Ω.Compatible J) (hΛ : Ω.IsLagrangian Λ) (hdim : finrank ℝ V = 2 * Fintype.card (Dart Eg)) :
    ∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
      (pairOperator J (Λ.map J.toLinearMap) Λ ν).IsInvertible := by
  obtain ⟨ε, hε, hInv⟩ := selectedWeight_standardBase G φ
  have hdim' : finrank ℝ (Fin (Fintype.card (Dart Eg)) → ℂ) = 2 * Fintype.card (Dart Eg) := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    simp [Nat.mul_comm]
  refine ⟨ε, hε, fun ν hν ↦ ?_⟩
  refine (pairOperator_base_isInvertible_iff_base hJ hΛ hdim (standardBaseForm_compatible _)
    (standardBaseReal_isLagrangian _) hdim' ν).mpr ?_
  exact hInv ν hν

end JainFirst.Unconditional.Polygon.Caps.Degree
