module

public import JainFirst.SmithFilteredComparison

/-!
# The unit-evaluation step of Smith's Proposition 4.6

After identifying the reduction of Theta with the A-infinity Yoneda comparison, Smith
evaluates the length-zero coefficient at a representative of the cohomological unit.
The evaluation map Pi is a quasi-isomorphism by Appendix B, and Pi composed with theta
acts as the identity on cohomology in characteristic two. This file proves the latter
deduction with an explicit cyclewise unit law. It does not assume the desired result
as a field of a comparison structure.

Constructing Pi for the mixed Hochschild complex and proving its quasi-isomorphism
(Appendix B, Corollary B.4) remain algebraic inputs. The cyclewise unit law below is
exactly the remaining cohomological unitality input, with the sign trivial in char 2.
-/

public noncomputable section

namespace JainFirst.SmithComparison

open LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The unit-evaluation argument. If `Pi` is injective on cohomology and the composite
`Pi theta` fixes every cycle modulo boundaries, then `theta` is a quasi-isomorphism.
Smith supplies the stronger assertion that `Pi` itself is a quasi-isomorphism. -/
theorem homologyMap_bijective_of_unit_evaluation
    (d : Module.End R M) (e : Module.End R N)
    (theta : M →ₗ[R] N) (Pi : N →ₗ[R] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (htheta : theta ∘ₗ d = e ∘ₗ theta) (hPi : Pi ∘ₗ e = d ∘ₗ Pi)
    (hPiInjective : Function.Injective (homologyMap Pi he hd hPi))
    (hUnit : ∀ x ∈ ker d, Pi (theta x) - x ∈ range d) :
    Function.Bijective (homologyMap theta hd he htheta) := by
  have hc (a : d.homology hd) :
      homologyMap Pi he hd hPi (homologyMap theta hd he htheta a) = a := by
    obtain ⟨x, rfl⟩ := d.homologyπ_surjective hd a
    simp only [homologyπ_apply, homologyMap_mk]
    rw [Submodule.Quotient.eq, mem_boundariesInKer]
    exact hUnit x.val x.property
  refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
  · rw [← hc a, ← hc b, h]
  · exact ⟨homologyMap Pi he hd hPi b, hPiInjective (hc _)⟩

end JainFirst.SmithComparison
