module

public import JainFirst.Floer.V6.Native
public import JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V6.Native
import all JainFirst.Floer.V4.Coherence

/-!
# The node-forgetful perturbation obligation

Boundary data are J₀, same-label pearls are unperturbed, and unmarked strips
have K = 0. Marked strips may use interior K, resolving the ambiguity identified
in the adversarial review. The existing V4 coherence predicate is reused on the
actual four supports. It is an OPEN premise, not a compactification theorem.
Morse subdivision/contraction and the auxiliary σ⁰ sector remain separate cards.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V6

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : DoubleTilt E}
  (D : Geometry G g) (K : V5_1.InteriorHamiltonians (E := E))

/-- The SAME K and J are boundary-flat, self-pearl-flat, strip-flat and node-forgetful.
No statement about actual boundary strata or gluing is inferred from these equations. -/
def NodeCompatiblePerturbations : Prop :=
  (∀ n X d z, z ∈ d.surface ∩ discBoundary →
    ∃ U ∈ 𝓝[d.surface] z, ∀ w ∈ U, ∀ p,
      K.realPart n X d w p = 0 ∧ K.imagPart n X d w p = 0 ∧
        (polygonData D K n X d).complexStructure w =
          V4.potentialProductStructure (Dart E)) ∧
  (∀ n X d, (∀ i, X i = X 0) → ∀ z p,
    K.realPart n X d z p = 0 ∧ K.imagPart n X d z p = 0 ∧
      (polygonData D K n X d).complexStructure z =
        V4.potentialProductStructure (Dart E)) ∧
  (∀ X d z p, K.realPart 1 X d z p = 0 ∧ K.imagPart 1 X d z p = 0) ∧
  ∃ A : FloerGeometry (form := sphereProductForm (Dart E)) (labels G g),
    V4.PerturbationCoherence A ∧
    (∀ n X d, A.polygonData n X d = polygonData D K n X d) ∧
    ∀ X Y, (∀ t p, (A.pairData X Y).hamiltonian (t, p) = 0) ∧
      ∀ t p, (A.pairData X Y).complexStructure.tangentEndomorphism (t, p) =
        (D.pairJ X Y t).toEndomorphism p

end JainFirst.Floer.V6
