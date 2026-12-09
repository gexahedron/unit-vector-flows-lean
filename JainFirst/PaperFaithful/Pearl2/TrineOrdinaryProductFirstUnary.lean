module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryFirstUnaryCarrier
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstCount
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinarySphereMorseExclusion
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.TrineFloerWeights

/-! Attach the two actual ordinary gradient rays to the computed
product-structure marked incidences on the same sheared Morse model
used for the other ordinary boundary calculations. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryFirst

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

/-- The ordinary conjugacy in sheared model coordinates, given the
inverse deformation in the unsheared projective coordinates. -/
def shearedModel (e : ProjectiveDiffeomorph) : ProjectiveDiffeomorph :=
  (Incidence.shearDiffeomorph.symm.trans e).trans Incidence.shearDiffeomorph

theorem stableOne_shearedModel (e : ProjectiveDiffeomorph) (q : TrineLevel) :
    q ∈ (cupInputField_adapted (shearedModel e)).flow.stableSet (cupInputPoint (shearedModel e) 1) ↔
      Incidence.ShearStableOne (e (projectiveTrineHomeomorph.symm q)) := by
  rw [OrdinaryMorse.mem_stableSet_projective_iff, Incidence.ShearStableOne, Incidence.shearField_stable_iff]
  change Incidence.shearDiffeomorph (e (Incidence.shearDiffeomorph.symm
        (Incidence.shearDiffeomorph (projectiveTrineDiffeomorph.symm q)))) ∈ _ ↔ _
  rw [Diffeomorph.symm_apply_apply]
  rfl

abbrev shearedMinimum (e : ProjectiveDiffeomorph) := cupInputPoint (shearedModel e) 0

theorem shearedMinimum_eq_axialBasePoint (e : ProjectiveDiffeomorph) (he : ∀ p, e p = p) :
    shearedMinimum e = Incidence.axialBasePoint := by
  have h : shearedModel e = Diffeomorph.refl Iₜ P ∞ := by
    ext p
    change Incidence.shearDiffeomorph (e (Incidence.shearDiffeomorph.symm p)) = p
    rw [he, Diffeomorph.apply_symm_apply]
  change cupInputPoint (shearedModel e) 0 = _
  rw [h, ← trineShearMorsePoint_zero]
  rfl

/-- The actual marked quotient with both whole ordinary rays for the
minimum and index-one point of the same chosen model. -/
abbrev ProductClassFibre (e : ProjectiveDiffeomorph) (B : IntegralTrineRelativeSecondHomology) :=
  Fibre (J := triangleProductStructure) (X := cupInputField (shearedModel e))
    (p := shearedMinimum e) (q := cupInputPoint (shearedModel e) 1) (B := B)

/-- On the same selected model, forgetting the pinned physical rays
gives exactly the moved ordinary incidence quotient. -/
def productClassFibreEquiv (e : ProjectiveDiffeomorph) (i : Fin 3) :
    ProductClassFibre e (trineDiagonalBasis i) ≃
      Incidence.OrdinaryProductFirstIncidence i (shearedMinimum e) e :=
  (equivIncidence (cupInputField_adapted (shearedModel e))
    (OrdinaryMorse.unstableSet_minimum (shearedModel e))).trans
    { toFun := fun u ↦ ⟨⟨u.val, u.property.1⟩, (stableOne_shearedModel e _).1 u.property.2⟩
      invFun := fun v ↦ ⟨v.val.val, v.val.property, (stableOne_shearedModel e _).2 v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The classwise fixed-product count persists with both physical rays
and all four physical critical points of each ordinary model allowed to move. -/
theorem productClassFibre_eventually_card_one (e : ℝ → ProjectiveDiffeomorph)
    (he : ContMDiff ((𝓘(ℝ)).prod Iₜ) Iₜ ∞ (fun a : ℝ × P ↦ e a.1 a.2))
    (he₀ : ∀ p, e 0 p = p)
    (hmin : ContMDiff 𝓘(ℝ) Iₜ ∞ (fun t ↦ shearedMinimum (e t))) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Nat.card (ProductClassFibre (e t) (trineDiagonalBasis i)) = 1 := by
  filter_upwards [Incidence.ordinaryProductFirstIncidence_eventually_card_one i
    (fun t ↦ shearedMinimum (e t)) hmin (shearedMinimum_eq_axialBasePoint (e 0) he₀)
    (fun a ↦ e a.1 a.2) he he₀] with t ht
  exact (Nat.card_congr (productClassFibreEquiv (e t) i)).trans ht

/-- A non-diagonal Maslov-two class has no first-entry configuration
on the literal product structure, even after moving the Morse data. -/
theorem productClassFibre_isEmpty_of_outside_basis (e : ProjectiveDiffeomorph)
    (B : IntegralTrineRelativeSecondHomology) (hμ : trineRelativeMaslov B = 2)
    (hB : ∀ i, B ≠ trineDiagonalBasis i) : IsEmpty (ProductClassFibre e B) := by
  constructor
  intro u
  obtain ⟨v, _⟩ := Quotient.exists_rep u
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support v.disc.map
    (v.disc.class_eq.symm ▸ hμ)
  exact hB i (v.disc.class_eq.symm.trans hi)

/-- The actual expected-zero first unary entry, retaining the integral
class before the degree equation and parity count. -/
abbrev RigidProductClassFibre (e : ProjectiveDiffeomorph) (B : IntegralTrineRelativeSecondHomology) :=
  {_u : ProductClassFibre e B // trineRelativeMaslov B = 2}

private def rigidProductEquiv (e : ProjectiveDiffeomorph)
    (B : IntegralTrineRelativeSecondHomology) (hB : trineRelativeMaslov B = 2) :
    RigidProductClassFibre e B ≃ ProductClassFibre e B where
  toFun := Subtype.val
  invFun u := ⟨u, hB⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The physical first unary counts and the literal marked-boundary
pushforwards agree class by class on nearby ordinary product data. -/
theorem productRigidFirstIncidence_eventually_sweep (e : ℝ → ProjectiveDiffeomorph)
    (he : ContMDiff ((𝓘(ℝ)).prod Iₜ) Iₜ ∞ (fun a : ℝ × P ↦ e a.1 a.2))
    (he₀ : ∀ p, e 0 p = p)
    (hmin : ContMDiff 𝓘(ℝ) Iₜ ∞ (fun t ↦ shearedMinimum (e t))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ B,
      (Nat.card (RigidProductClassFibre (e t) B) : ZMod 2) =
        (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
          (triangleClasswiseSecondEvaluationCycle (shearedMinimum (e t)) B) := by
  classical
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin 3,
      Nat.card (ProductClassFibre (e t) (trineDiagonalBasis i)) = 1 :=
    eventually_all.2 (productClassFibre_eventually_card_one e he he₀ hmin)
  filter_upwards [hc] with t ht B
  by_cases hB : ∃ i : Fin 3, B = trineDiagonalBasis i
  · obtain ⟨i, rfl⟩ := hB
    have hcyc : triangleClasswiseSecondEvaluationCycle (shearedMinimum (e t)) (trineDiagonalBasis i) =
        triangleSecondEvaluationCycle i (shearedMinimum (e t)) := by
      rw [triangleClasswiseSecondEvaluationCycle, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [show ¬trineDiagonalBasis i = trineDiagonalBasis j from
          fun h ↦ hj (trineDiagonalBasis.injective h).symm]
      · simp
    rw [Nat.card_congr (rigidProductEquiv (e t) _ (trineRelativeMaslov_diagonalBasis i)), ht,
      Nat.cast_one, hcyc, triangleSecondEvaluationCycle_eq_boundary,
      trine_kronecker_discBoundaryModTwo i Pearl.triangleDegreeOne Pearl.triangleDegreeOne_ne_zero]
  · have hout (i : Fin 3) : B ≠ trineDiagonalBasis i := fun h ↦ hB ⟨i, h⟩
    let hempty : IsEmpty (RigidProductClassFibre (e t) B) :=
      ⟨fun u ↦ (productClassFibre_isEmpty_of_outside_basis (e t) B u.property hout).false u.val⟩
    let := hempty
    simp [triangleClasswiseSecondEvaluationCycle, hout]

end JainFirst.PaperFaithful.Pearl2.OrdinaryFirst
