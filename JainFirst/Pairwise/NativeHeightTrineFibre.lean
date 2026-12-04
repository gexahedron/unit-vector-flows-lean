module

public import JainFirst.Pairwise.TrineHeightCriticalDiscClasses
public import JainFirst.Native.TrineDiscEvaluationHomeomorph
public import JainFirst.Floer.V4.Cards.PotentialCounts
import all JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.Pairwise.TrineGlobalStrips

/-!
# The complete true native lower height-trine disc fibre

The original native determinant agrees with the existing trine relative
Maslov on every full integral class. This changes only the index proof in
the original fibre. The already constructed exhaustive round trine quotient
therefore gives all three original diagonal classes, one actual orbit per
class through every physical boundary point. No finite model, regularity
certificate or numerical Maslov calibration is supplied.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeHeightTrine

open Floer Floer.V4 TrineAmbient NativeInterface.V2 PaperFaithful.Pearl2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "J₀" => triangleProductStructure

/-- The native determinant is used on the same entire original fibre;
the comparison changes only its index proof, not its class or quotient. -/
def relativeFibreEquiv (p : globalTrine) :
    MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p ≃
      MaslovTwoEvaluationFiber J₀ (fun B ↦ trineRelativeMaslov B) p :=
  Equiv.sigmaCongr
    ((Equiv.refl (DiscClass globalTrine)).subtypeEquiv (fun B ↦ by
      change trineNativeBoundaryMaslov false B = 2 ↔ trineRelativeMaslov B = 2
      rw [trineNativeBoundaryMaslov_trine]))
    (fun _ ↦ Equiv.refl _)

theorem relativeFibreEquiv_class (p : globalTrine)
    (u : MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p) :
    (relativeFibreEquiv p u).1.val = u.1.val := rfl

/-- Every original native Maslov-two marked orbit occurs exactly once
in the three actual diagonal classes. -/
def evaluationEquiv (p : globalTrine) :
    Fin 3 ≃ MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p :=
  (triangleEvaluationFibreEquiv p).symm.trans (relativeFibreEquiv p).symm

/-- The exhaustive correspondence retains the entire original integral class. -/
theorem evaluationEquiv_class (p : globalTrine) (i : Fin 3) :
    (evaluationEquiv p i).1.val = trineDiagonalBasis i := by
  change ((triangleEvaluationFibreEquiv p).symm i).1.val = _
  simpa only [PaperFaithful.Pearl.triangleEvaluationClass, Equiv.apply_symm_apply] using
    triangleEvaluationFibreEquiv_class p ((triangleEvaluationFibreEquiv p).symm i)

/-- Finiteness of the complete original true-native fibre is derived. -/
instance finite_evaluationFiber (p : globalTrine) :
    Finite (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p) :=
  Finite.of_equiv _ (evaluationEquiv p)

theorem card_evaluationFiber (p : globalTrine) :
    Nat.card (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p) = 3 := by
  rw [← Nat.card_congr (evaluationEquiv p)]
  simp

theorem nativeMaslov_diagonalBasis (i : Fin 3) :
    trineNativeBoundaryMaslov false (trineDiagonalBasis i) = 2 := by
  rw [trineNativeBoundaryMaslov_trine]
  exact trineRelativeMaslov_diagonalBasis i

/-- The exact classwise quotient has its original evaluation homeomorphism. -/
def classEvaluationHomeomorph (i : Fin 3) :
    DiscModuli (L := globalTrine) J₀ 1 (trineDiagonalBasis i) ≃ₜ globalTrine :=
  triangleClassEvaluationHomeomorph i

theorem classEvaluationHomeomorph_apply (i : Fin 3)
    (u : DiscModuli (L := globalTrine) J₀ 1 (trineDiagonalBasis i)) :
    classEvaluationHomeomorph i u = DiscModuli.eval 0 u :=
  triangleClassEvaluationHomeomorph_apply i u

/-- Each original supported class has one complete marked quotient point. -/
theorem card_classFiber (i : Fin 3) (p : globalTrine) :
    Nat.card (DiscEvaluationFiber J₀ (trineDiagonalBasis i) p) = 1 :=
  Native.Slice.Block.card_triangleClassFiber i p

/-- On every actual native Maslov-two full class, nonempty original
evaluation fibres are precisely the three original diagonal classes. -/
theorem classFiber_nonempty_iff (B : DiscClass globalTrine)
    (hB : trineNativeBoundaryMaslov false B = 2) (p : globalTrine) :
    Nonempty (DiscEvaluationFiber J₀ B p) ↔ ∃ i : Fin 3, B = trineDiagonalBasis i := by
  constructor
  · rintro ⟨u⟩
    obtain ⟨i, hi⟩ := (evaluationEquiv p).surjective ⟨⟨B, hB⟩, u⟩
    have hc := congrArg (fun w : MaslovTwoEvaluationFiber J₀
      (trineNativeBoundaryMaslov false) p ↦ w.1.val) hi
    rw [evaluationEquiv_class] at hc
    exact ⟨i, hc.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(triangleClassFibreUnique i p).default⟩

/-- Every additive weight on the full original integral class is summed
over the entire native fibre with one contribution per diagonal class. -/
theorem sum_evaluationFiber {R : Type*} [AddCommMonoid R]
    (p : globalTrine) (weight : DiscClass globalTrine → R) :
    (letI := Fintype.ofFinite
      (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p)
      ∑ u : MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov false) p,
        weight u.1.val) = ∑ i : Fin 3, weight (trineDiagonalBasis i) :=
  sum_maslovTwoEvaluationFiber_eq_sum J₀ (trineNativeBoundaryMaslov false) p
    (evaluationEquiv p) trineDiagonalBasis (evaluationEquiv_class p) weight

/-- The existing actual disc potential is the complete original three-class sum. -/
theorem potential_eq_sum {K : Type} [Field K]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (TopCat.of TrineProduct)}
    (β : BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of TrineProduct) globalTrine)
      (ModuleCat.of ℤ (Additive Kˣ)) χ) (p : globalTrine) :
    discPotential J₀ β (trineNativeBoundaryMaslov false) p =
      ∑ i : Fin 3, (Additive.toMul (β.evaluate (trineDiagonalBasis i)) : Kˣ).val :=
  discPotential_eq_sum_of_classEquiv J₀ (trineNativeBoundaryMaslov false) p
    (evaluationEquiv p) trineDiagonalBasis (evaluationEquiv_class p) β

end JainFirst.Pairwise.NativeHeightTrine
