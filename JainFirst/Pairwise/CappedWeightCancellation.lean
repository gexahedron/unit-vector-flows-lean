module

public import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Cap cancellation for multiplicative Floer weights

Written additively in the abelian coefficient group. For actual units, use
`U := Additive Rˣ`. This finite calculation proves cap independence and
multiplicativity without constructing an H² class or a relative cochain.
-/
namespace JainFirst.Pairwise.CappedWeightCancellation

variable {S P Q U : Type*}
variable [AddCommGroup S] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup U]

/-- The sum represents the product of the sphere and two cap weights. -/
def weight (χ : S →+ U) (δP : P →+ U) (δQ : Q →+ U)
    (s : S) (p : P) (q : Q) : U := χ s + δP p + δQ q

/-- Changing the two caps by ambient spheres leaves the total weight fixed. -/
theorem cap_independent
    (χ : S →+ U) (δP : P →+ U) (δQ : Q →+ U)
    (iP : S →+ P) (iQ : S →+ Q)
    (hP : δP.comp iP = χ) (hQ : δQ.comp iQ = χ)
    (s a b : S) (p : P) (q : Q) :
    weight χ δP δQ (s - a - b) (p + iP a) (q + iQ b) =
      weight χ δP δQ s p q := by
  have ha : δP (iP a) = χ a := congrArg (fun f : S →+ U => f a) hP
  have hb : δQ (iQ b) = χ b := congrArg (fun f : S →+ U => f b) hQ
  simp only [weight, map_sub, map_add, ha, hb]
  abel

/-- Gluing adds all three classes, so the coefficient weights multiply. -/
theorem gluing
    (χ : S →+ U) (δP : P →+ U) (δQ : Q →+ U)
    (s₁ s₂ : S) (p₁ p₂ : P) (q₁ q₂ : Q) :
    weight χ δP δQ (s₁ + s₂) (p₁ + p₂) (q₁ + q₂) =
      weight χ δP δQ s₁ p₁ q₁ + weight χ δP δQ s₂ p₂ q₂ := by
  simp only [weight, map_add]
  abel

end JainFirst.Pairwise.CappedWeightCancellation
