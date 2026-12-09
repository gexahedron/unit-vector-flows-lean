module

public import JainFirst.PaperFaithful.Pearl2.TrineVariableFirstIncidence
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinarySelectedFirstIncidence
import all JainFirst.PaperFaithful.Pearl2.TrineVariableFirstIncidence
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinarySelectedFirstIncidence
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstUnary
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.TrineFloerWeights
import JainFirst.J0FixedDiscCompactness

/-! The nearby ordinary unary string counts with the same actual
physical Morse fields and the same integral labels as the sweep. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V5.Morse3 JainFirst.DiscSobolev
open scoped BigOperators ContDiff ENNReal LinearAlgebra.Projectivization Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open Incidence MorseCarriers OrdinaryFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

local notation "V" => TrineComplexCoordinates
local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

omit [NormedSpace ℝ T] in
private theorem eventually_maslovTwo_support_tame_path
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ s : ℕ → T, Tendsto s atTop (𝓝 0) → StructuresConverge (J ∘ s) triangleProductStructure) :
    ∀ᶠ t in 𝓝 (0 : T), ∀ u : HolomorphicDisc triangleModel triangle (J t),
      trineRelativeMaslov u.val.relClass = 2 → ∃ i : Fin 3, u.val.relClass = trineDiagonalBasis i := by
  classical
  by_contra H
  have hbad : ∃ᶠ t in 𝓝 (0 : T), ∃ u : HolomorphicDisc triangleModel triangle (J t),
      trineRelativeMaslov u.val.relClass = 2 ∧ ∀ i : Fin 3, u.val.relClass ≠ trineDiagonalBasis i := by
    refine (not_eventually.1 H).mono fun t ht ↦ ?_
    push Not at ht
    exact ht
  obtain ⟨s, hs, h⟩ := exists_seq_forall_of_frequently hbad
  choose u hu ha using h
  obtain ⟨σ, v, -, hv, -, hc⟩ := triangle_maslovTwo_limit_of_tame (J ∘ s) (fun n ↦ hJ (s n)) (hconv s hs) u hu
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support v hv
  obtain ⟨n, hn⟩ := hc.exists
  exact ha (σ n) i (hn.trans hi)

/-- The quotient on the actual first ordinary pearl string at a varying
structure is the literal two-marked incidence for its own moved field.
The two complete half-trajectories are reconstructed at the marks. -/
def firstClassEquiv_variableIncidence
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct} (hJ : trineProductForm.Tames J)
    (e : T → ProjectiveDiffeomorph) (t : T) {B : IntegralTrineRelativeSecondHomology}
    (hB : trineRelativeMaslov B = 2) :
    FirstClassFibre J (shearedModel (e t)) B ≃
      BasedSecondIncidence J B (shearedMinimum (e t)) (movedStableOne (fun v ↦ e v.1 v.2) t) :=
  (firstClassEquivRaw (shearedModel (e t)) hJ hB).trans
    ((equivIncidence (cupInputField_adapted (shearedModel (e t)))
      (OrdinaryMorse.unstableSet_minimum (shearedModel (e t)))).trans
      { toFun := fun u ↦ ⟨u.val, u.property.1, (stableOne_shearedModel (e t) _).1 u.property.2⟩
        invFun := fun v ↦ ⟨v.val, v.property.1, (stableOne_shearedModel (e t) _).2 v.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
private theorem firstClass_isEmpty_outside_of_tame_support
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct} (hJ : trineProductForm.Tames J)
    (e : T → ProjectiveDiffeomorph) (t : T) {B : IntegralTrineRelativeSecondHomology}
    (hB : trineRelativeMaslov B = 2) (hout : ∀ i : Fin 3, B ≠ trineDiagonalBasis i)
    (h : ∀ u : HolomorphicDisc triangleModel triangle J,
      trineRelativeMaslov u.val.relClass = 2 → ∃ i, u.val.relClass = trineDiagonalBasis i) :
    IsEmpty (FirstClassFibre J (shearedModel (e t)) B) := by
  constructor
  intro u
  let v := firstClassEquiv_variableIncidence hJ e t hB u
  obtain ⟨w, _⟩ := Quotient.exists_rep v.val
  obtain ⟨i, hi⟩ := h w.map (w.class_eq.symm ▸ hB)
  exact hout i (w.class_eq.symm.trans hi)

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

include hq in
/-- Every diagonal Maslov-two class has exactly one ordinary first
configuration throughout one parameter neighbourhood. Every other
class has an empty first fibre. -/
theorem ordinaryUnary_eventually_variable_firstIntegralTable [CompleteSpace T]
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ s : ℕ → T, Tendsto s atTop (𝓝 0) → StructuresConverge (J ∘ s) triangleProductStructure)
    (hCJ : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (e : T → ProjectiveDiffeomorph)
    (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ (fun a : T × P ↦ e a.1 a.2))
    (he₀ : ∀ p, e 0 p = p)
    (hmin : ContMDiff 𝓘(ℝ, T) Iₚ ∞ (fun t ↦ shearedMinimum (e t))) :
    ∀ᶠ t in 𝓝 (0 : T),
      (∀ i : Fin 3, Nat.card (FirstClassFibre (J t) (shearedModel (e t)) (trineDiagonalBasis i)) = 1) ∧
      ∀ B, (∀ i : Fin 3, B ≠ trineDiagonalBasis i) → IsEmpty (FirstClassFibre (J t) (shearedModel (e t)) B) := by
  classical
  have hmin₀ := shearedMinimum_eq_axialBasePoint (e 0) he₀
  have hminC := (hmin.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffAt (x := (0 : T))
  have hv := eventually_all.2 (fun i : Fin 3 ↦
    eventually_card_one_variableFirstIncidence hq i J hJ₀ hJ hconv (hCJ i)
      (fun t ↦ shearedMinimum (e t)) hmin₀ hminC (fun a ↦ e a.1 a.2) he he₀)
  filter_upwards [hv, eventually_maslovTwo_support_tame_path J hJ hconv] with t ht hs
  refine ⟨fun i ↦ (Nat.card_congr (firstClassEquiv_variableIncidence (hJ t) e t
    (trineRelativeMaslov_diagonalBasis i))).trans (ht i), ?_⟩
  intro B h
  by_cases hB : trineRelativeMaslov B = 2
  · exact firstClass_isEmpty_outside_of_tame_support (hJ t) e t hB h hs
  · exact firstClass_isEmpty_of_ne_maslovTwo (J := J t) (shearedModel (e t)) hB

include hq in
/-- The actual nearby integral-class coefficients agree on the same
ordinary fields with the product reference coefficients. -/
theorem ordinaryUnary_eventually_variable_firstCard_eq_product [CompleteSpace T]
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ s : ℕ → T, Tendsto s atTop (𝓝 0) → StructuresConverge (J ∘ s) triangleProductStructure)
    (hCJ : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (e : T → ProjectiveDiffeomorph)
    (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ (fun a : T × P ↦ e a.1 a.2))
    (he₀ : ∀ p, e 0 p = p)
    (hmin : ContMDiff 𝓘(ℝ, T) Iₚ ∞ (fun t ↦ shearedMinimum (e t))) :
    ∀ᶠ t in 𝓝 (0 : T), ∀ B,
      Nat.card (FirstClassFibre (J t) (shearedModel (e t)) B) =
        Nat.card (FirstClassFibre triangleProductStructure (shearedModel (e t)) B) := by
  classical
  have hCJ₀ (i : Fin 3) : ContDiff ℝ 1 (fun x : T × V ↦
      triangleProductStructure.chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2) := by
    rw [show (fun x : T × V ↦ triangleProductStructure.chartPushforward
      (axialAffineChart i).toOpenPartialHomeomorph x.2) = fun _ ↦ standardComplexEndomorphism from
      funext fun x ↦ axialAffineChart_productCoefficient i x.2]
    exact contDiff_const
  have hprod := ordinaryUnary_eventually_variable_firstIntegralTable hq
    (fun _ : T ↦ triangleProductStructure) rfl (fun _ ↦ triangleProductStructure_tames)
    (fun _ _ ↦ structuresConverge_const _) hCJ₀ e he he₀ hmin
  filter_upwards [ordinaryUnary_eventually_variable_firstIntegralTable hq J hJ₀ hJ hconv hCJ e he he₀ hmin,
    hprod] with t hV hP B
  by_cases h : ∃ i : Fin 3, B = trineDiagonalBasis i
  · obtain ⟨i, rfl⟩ := h
    exact (hV.1 i).trans (hP.1 i).symm
  · push Not at h
    exact Nat.card_congr (@Equiv.equivOfIsEmpty _ _ (hV.2 B h) (hP.2 B h))

include hq in
/-- On the same ordinary moving fields, the literal nearby variable
structure's first differential agrees with the computed integral-class
marked sweep at its own minimum. -/
theorem ordinaryUnary_eventually_variable_firstIncidence [CompleteSpace T]
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ s : ℕ → T, Tendsto s atTop (𝓝 0) → StructuresConverge (J ∘ s) triangleProductStructure)
    (hCJ : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (e : T → ProjectiveDiffeomorph)
    (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ (fun a : T × P ↦ e a.1 a.2))
    (he₀ : ∀ p, e 0 p = p)
    (hmin : ContMDiff 𝓘(ℝ, T) Iₚ ∞ (fun t ↦ shearedMinimum (e t))) :
    ∀ᶠ t in 𝓝 (0 : T), ∀ B,
      (Nat.card (FirstClassFibre (J t) (shearedModel (e t)) B) : ZMod 2) =
        (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
          (triangleClasswiseSecondEvaluationCycle (shearedMinimum (e t)) B) := by
  classical
  filter_upwards [ordinaryUnary_eventually_variable_firstIntegralTable hq J hJ₀ hJ hconv hCJ e he he₀ hmin]
    with t ht B
  by_cases h : ∃ i : Fin 3, B = trineDiagonalBasis i
  · obtain ⟨i, rfl⟩ := h
    have hcyc : triangleClasswiseSecondEvaluationCycle (shearedMinimum (e t)) (trineDiagonalBasis i) =
        triangleSecondEvaluationCycle i (shearedMinimum (e t)) := by
      rw [triangleClasswiseSecondEvaluationCycle, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [show ¬trineDiagonalBasis i = trineDiagonalBasis j from
          fun h ↦ hj (trineDiagonalBasis.injective h).symm]
      · simp
    rw [ht.1 i, Nat.cast_one, hcyc, triangleSecondEvaluationCycle_eq_boundary,
      trine_kronecker_discBoundaryModTwo i Pearl.triangleDegreeOne Pearl.triangleDegreeOne_ne_zero]
  · push Not at h
    let := ht.2 B h
    simp [triangleClasswiseSecondEvaluationCycle, h]

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
