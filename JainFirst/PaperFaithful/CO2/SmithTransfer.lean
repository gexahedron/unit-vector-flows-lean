module

public import JainFirst.PaperFaithful.CO.Smith
import all JainFirst.PaperFaithful.CO.Smith
import all JainFirst.ClosedOpenGeneration
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Smith C and the minimal same-map square

Smith v4, Theorem C (PDF page 6), asserts that the completed map Theta is a
quasi-isomorphism and gives the injectivity transfer for every ground-field
subspace. It also allows coefficients S/I for I contained in the local-system
maximal ideal. The diagram is (1.4), PDF page 5. The quantum source is over k.

The algebra below needs only injectivity of H(Theta), not of H(Phi_*). Commutativity
need only be checked on the fixed quantum incidence basis. The alternative source
transfer theorem assumes Theorem C's stated transfer once, together with explicit
identifications of its two maps. It does not also assume its internal proof.
-/

public noncomputable section

open LinearMap
open JainFirst.PaperFaithful.CO

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

section Square

variable {k Q B H Z : Type} [Field k]
  [AddCommGroup Q] [Module k Q] [AddCommGroup B] [Module k B]
  [AddCommGroup H] [Module k H] [AddCommGroup Z] [Module k Z]

/-- Injectivity of the bottom comparison and its commuting square give exactly the
subspace transfer of Smith C. The right comparison need not be injective. -/
theorem smithCTransfer_of_square (completed : Q →ₗ[k] B) (co : Q →ₗ[k] H)
    (theta : B →ₗ[k] Z) (phi : H →ₗ[k] Z)
    (hTheta : Function.Injective theta)
    (hsame : theta ∘ₗ completed = phi ∘ₗ co) : SmithCTransfer completed co := by
  intro V hV
  exact closedOpen_injective_of_completed_comparison (completed ∘ₗ V.subtype) theta
    (co ∘ₗ V.subtype) phi hV hTheta (by
      rw [← LinearMap.comp_assoc, hsame, LinearMap.comp_assoc])

/-- On the actual finite-support quantum source the same-map obligation is just one
equality per incidence cell, including the empty cell. -/
theorem smithCTransfer_of_basis_square {I : Type}
    (completed : (I →₀ k) →ₗ[k] B) (co : (I →₀ k) →ₗ[k] H)
    (theta : B →ₗ[k] Z) (phi : H →ₗ[k] Z)
    (hTheta : Function.Injective theta)
    (hsame : ∀ a, theta (completed (Finsupp.single a 1)) =
      phi (co (Finsupp.single a 1))) : SmithCTransfer completed co := by
  apply smithCTransfer_of_square completed co theta phi hTheta
  apply Finsupp.basisSingleOne.ext
  intro a
  exact hsame a

end Square

section SourceTransfer

variable {k I QS BS HS BN HN : Type} [Field k]
  [AddCommGroup QS] [Module k QS] [AddCommGroup BS] [Module k BS]
  [AddCommGroup HS] [Module k HS] [AddCommGroup BN] [Module k BN]
  [AddCommGroup HN] [Module k HN]

/-- Apply the source's precise Theorem C transfer to counted maps, after identifying
both maps on every quantum basis cell. The completed-target identification need only
be injective, and no condition is imposed on the right comparison map. -/
theorem injective_of_source_smithC
    (sourceCompleted : QS →ₗ[k] BS) (sourceCO : QS →ₗ[k] HS)
    (hTheoremC : SmithCTransfer sourceCompleted sourceCO)
    (completed : (I →₀ k) →ₗ[k] BN) (co : (I →₀ k) →ₗ[k] HN)
    (quantum : (I →₀ k) ≃ₗ[k] QS) (left : BN →ₗ[k] BS) (right : HN →ₗ[k] HS)
    (hLeft : Function.Injective left)
    (hCompleted : ∀ a, left (completed (Finsupp.single a 1)) =
      sourceCompleted (quantum (Finsupp.single a 1)))
    (hCO : ∀ a, right (co (Finsupp.single a 1)) =
      sourceCO (quantum (Finsupp.single a 1)))
    (hInjective : Function.Injective completed) : Function.Injective co := by
  have hc : left ∘ₗ completed = sourceCompleted ∘ₗ quantum.toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    exact hCompleted
  have ho : right ∘ₗ co = sourceCO ∘ₗ quantum.toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    exact hCO
  have hs : Function.Injective sourceCompleted := by
    intro a b hab
    obtain ⟨a, rfl⟩ := quantum.surjective a
    obtain ⟨b, rfl⟩ := quantum.surjective b
    apply congrArg quantum
    apply hInjective
    apply hLeft
    change (left ∘ₗ completed) a = (left ∘ₗ completed) b
    simpa only [hc, LinearMap.comp_apply, LinearEquiv.coe_coe] using hab
  have hsco := CO.injective_of_smithCTransfer sourceCompleted sourceCO hTheoremC hs
  intro a b hab
  apply quantum.injective
  apply hsco
  change (sourceCO ∘ₗ quantum.toLinearMap) a = (sourceCO ∘ₗ quantum.toLinearMap) b
  rw [← ho]
  exact congrArg right hab

end SourceTransfer

end JainFirst.PaperFaithful.CO2
