module

public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Endpoint gauge from equality on closed labelled classes

Two evaluations agreeing on the kernel of the actual boundary map differ on
an open class by the difference of two endpoint terms. No topological path
from a chosen base chord to every other chord is needed: select a representative
of each coset of the image of the boundary, and lift each endpoint's difference
from its coset representative.
-/

public noncomputable section

namespace JainFirst.Pairwise

variable {A B C Γ : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Agreement on closed classes produces a single gauge on all endpoints,
not separate unrelated constants for each ordered pair. -/
theorem exists_endpoint_gauge_of_agree_on_closed
    (boundary : A →ₗ[ℤ] B) (old new : A →ₗ[ℤ] C) (endChain : Γ → B)
    (hclosed : ∀ a, boundary a = 0 → new a = old a) :
    ∃ gauge : Γ → C, ∀ (input output : Γ) (a : A),
      boundary a = endChain input - endChain output →
        new a - old a = gauge input - gauge output := by
  let cls (x : Γ) : B ⧸ boundary.range := Submodule.Quotient.mk (endChain x)
  have hrep (x : Γ) : endChain x - Quotient.out (cls x) ∈ boundary.range :=
    (Submodule.Quotient.eq _).mp (Submodule.Quotient.mk_out (cls x)).symm
  choose ref href using fun x ↦ LinearMap.mem_range.1 (hrep x)
  let diff : A →ₗ[ℤ] C := new - old
  refine ⟨fun x ↦ diff (ref x), ?_⟩
  intro x y a ha
  have hxy : cls x = cls y := (Submodule.Quotient.eq _).2 ⟨a, ha⟩
  have hb : boundary (a - (ref x - ref y)) = 0 := by
    rw [map_sub, map_sub, ha, href, href, hxy]
    abel
  have hd : diff (a - (ref x - ref y)) = 0 := by
    change new _ - old _ = 0
    rw [hclosed _ hb, sub_self]
  rw [map_sub, map_sub, sub_eq_zero] at hd
  exact hd

end JainFirst.Pairwise
