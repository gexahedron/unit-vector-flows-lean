module

public import JainFirst.SeveralInfinitesimals
public import JainFirst.SeveralRaisingOperators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.CharP.Algebra

/-! # One labelled strip complex for a product of projective Morse bases -/

@[expose] public noncomputable section
namespace JainFirst.Unconditional.PSS

variable {k ι Γ : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι] {n : ℕ}
local notation "I" => ι → Fin (n + 1)
local notation "V" => (ι → Fin (n + 1)) →₀ k
local notation "morse" => Finsupp.basisSingleOne (R := k) (ι := ι → Fin (n + 1))
local notation "R" => TrivSqZeroExt k (ι → k)

/-- Each rigid strip has one relative class and all its upper-boundary bits.
The geometric inputs are the mixed boundary identity, the confined comparison
basis at energy zero, and the total-degree bounds for the same differential. -/
def ProductInfinitesimalStrips (weight : Γ → k) (D : Module.End k V) : Prop :=
  ∃ (size : I → I → ℕ) (rel : ∀ p q, Fin (size p q) → Γ)
    (bits : ∀ p q, Fin (size p q) → ι → Bool) (Q : ι → Module.End k V)
    (F G D₀ : Module.End k V) (F₁ Q₀ : ι → Module.End k V),
    (∀ p q, (∑ r : Fin (size p q), TrivSqZeroExt.inl (weight (rel p q r)) *
        SeveralInfinitesimals.pathWeight (bits p q r) : R) =
      ⟨D (Finsupp.single p 1) q, fun j => Q j (Finsupp.single p 1) q⟩) ∧
    (let L : TrivSqZeroExt (Module.End k V) (ι → Module.End k V) := ⟨D, Q⟩
     L * L = 0) ∧
    (∀ v, G (F v) = v) ∧ (∀ v, D₀ (F v) = 0) ∧
    D (F (morse (fun _ => 0))) = D₀ (F (morse (fun _ => 0))) ∧
    (∀ (j : ι) (a : Fin n) (p : I), p j = a.castSucc →
      D₀ (F₁ j (morse p)) + Q₀ j (F (morse p)) = F (morse (Function.update p j a.succ))) ∧
    ∀ (j : ι) (p : I), Q j (F (morse p)) - Q₀ j (F (morse p)) ∈
      Submodule.span k ((fun l => F (morse l)) '' {l | SeveralRaisingOperators.totalDegree l <
        SeveralRaisingOperators.totalDegree p + 1})

/-- The common comparison basis may mix generators of repeated degree.
Applying the raising operators successively kills the full ordinary differential. -/
theorem ProductInfinitesimalStrips.differential_zero {weight : Γ → k} {D : Module.End k V}
    (h : ProductInfinitesimalStrips weight D) : D = 0 := by
  obtain ⟨_, _, _, Q, F, G, D₀, F₁, Q₀, _, sq, hGF, hD₀, bottom, first, lower⟩ := h
  let L : TrivSqZeroExt (Module.End k V) (ι → Module.End k V) := ⟨D, Q⟩
  let : CharP (Module.End k V) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k V)).injective 2
  have inj : Function.Injective F := fun v w eqn => by
    simpa only [hGF] using congrArg G eqn
  let e := LinearEquiv.ofBijective F ⟨inj, LinearMap.surjective_of_injective inj⟩
  let b := (morse).map e
  have zero := SeveralRaisingOperators.eq_zero_of_comp_eq_zero_of_leftInverse D₀ F G hGF hD₀
  apply SeveralRaisingOperators.eq_zero_of_product_raising b D Q
    (fun j => DFunLike.congr_fun (SeveralInfinitesimals.commute_of_square_zero L sq j))
  · exact bottom.trans (hD₀ _)
  · intro j a p hp
    refine ⟨1, one_ne_zero, ?_⟩
    have lead := first j a p hp
    rw [zero, LinearMap.zero_apply, zero_add] at lead
    rw [one_smul]
    change Q j (F (morse p)) - F (morse (Function.update p j a.succ)) ∈ _
    rw [← lead]
    exact lower j p

end JainFirst.Unconditional.PSS
