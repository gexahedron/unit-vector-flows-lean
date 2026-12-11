module

public import JainFirst.Pairwise.RawStripExactness

/-!
# A triangle on independent endpoint data

The selected cylindrical triangle has the actual independently chosen end
operators. It need not become a strict triangle on the ordinary stage
operators. Four concrete one-sided retracts suffice: from the ordinary
sphere operator to its incoming and outgoing representatives, from the
outgoing representative to the triangular operator, and from the incoming
torus representative to the ordinary torus operator.

This is an algebraic certificate. Its auxiliary operators and maps must
still be instantiated by the original selected native count matrices,
continuation counts and counted homotopies. No such geometric construction
is asserted here, and no operator square is an input.
-/

@[expose] public section

namespace JainFirst.Pairwise

open TwoBlockAcyclicity

universe u

variable {K S T : Type u} [Ring K]
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]

/-- The literal identity maps give the reflexive operator retract. -/
def ChainRetract.refl (d : S →ₗ[K] S) : ChainRetract d d where
  i := LinearMap.id
  p := LinearMap.id
  h := 0
  inclusion _ := rfl
  projection _ := rfl
  homotopy _ := by simp

/-- The auxiliary spaces carry the actual incoming sphere, incoming torus
and outgoing operators when the certificate is geometrically instantiated.
Only the four displayed retract directions are required. -/
inductive RetractedEdgeComparison (s : S →ₗ[K] S) (t : T →ₗ[K] T) : Type (u + 1)
  | sphereUpper {U W O : Type u}
      [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
      [AddCommGroup O] [Module K O]
      (dU : U →ₗ[K] U) (dW : W →ₗ[K] W) (dO : O →ₗ[K] O)
      (a : W →ₗ[K] U) (cross : dU.comp a + a.comp dW = 0)
      (sphereIncoming : ChainRetract dU s)
      (sphereOutgoing : ChainRetract dO s)
      (cylinder : ChainRetract (triangular dU a dW) dO)
      (torusIncoming : ChainRetract t dW)
  | sphereLower {U W O : Type u}
      [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
      [AddCommGroup O] [Module K O]
      (dU : U →ₗ[K] U) (dW : W →ₗ[K] W) (dO : O →ₗ[K] O)
      (a : U →ₗ[K] W) (cross : dW.comp a + a.comp dU = 0)
      (sphereIncoming : ChainRetract dU s)
      (sphereOutgoing : ChainRetract dO s)
      (cylinder : ChainRetract (triangular dW a dU) dO)
      (torusIncoming : ChainRetract t dW)

/-- The primitive property passes through the actual auxiliary triangle
and the four one-sided operator retracts. -/
theorem RetractedEdgeComparison.torus_acyclic
    {s : S →ₗ[K] S} {t : T →ₗ[K] T}
    (e : RetractedEdgeComparison s t) (h : Acyclic s) : Acyclic t := by
  cases e with
  | sphereUpper dU dW dO a cross sphereIncoming sphereOutgoing cylinder torusIncoming =>
    exact torusIncoming.acyclic (lower_of_total_and_upper_of_cross dU a dW cross
      (cylinder.acyclic (sphereOutgoing.acyclic h)) (sphereIncoming.acyclic h))
  | sphereLower dU dW dO a cross sphereIncoming sphereOutgoing cylinder torusIncoming =>
    exact torusIncoming.acyclic (upper_of_total_and_lower_of_cross dW a dU cross
      (cylinder.acyclic (sphereOutgoing.acyclic h)) (sphereIncoming.acyclic h))

/-- A triangle already on the ordinary spaces is a special case, with
identity endpoint comparisons. This does not strictify an independent one. -/
def EdgeComparison.toRetractedEdgeComparison
    {s : S →ₗ[K] S} {t : T →ₗ[K] T}
    (e : EdgeComparison s t) : RetractedEdgeComparison s t := by
  cases e with
  | sphereUpper a cross c =>
    exact .sphereUpper s t s a cross (.refl s) (.refl s) c (.refl t)
  | sphereLower a cross c =>
    exact .sphereLower s t s a cross (.refl s) (.refl s) c (.refl t)

end JainFirst.Pairwise
