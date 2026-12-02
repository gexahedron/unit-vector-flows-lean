module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Interface
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.HostTransport
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.FibreConjugation
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface

/-!
# Package A of node `cap-degree`: the host transports in the frozen interface

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11 (the half-plane
operator does not depend on the end of the host carrying the cap, nor on a complex-linear change
of fibre). The three interface statements of `Degree/Interface.lean`:

* **`transportK R V : TransportK R V`** — an input cap of any end and the input cap of the first
  input end `firstInput hn` (T-k, `inputCap_transport`);
* **`transportOut R V : TransportOut R V`** — the output cap and the input cap of the first input
  end with the same path (T-ι, `outputCap_transport`);
* **`transportFibre R V : TransportFibre R V`** — fibre conjugation (T-J, `inputCap_fibre_transport`).

Each comes from continuous linear equivalences of the literal completions `PolygonW1p` and targets
`PolygonLp` intertwining the literal `capOperator`s (exact changes of variables under holomorphic
disc automorphisms combined with a bounded conformal factor, or a constant fibre map); the
hypotheses `i ≠ 0` and `0 ≤ L` of the interface are not used.
-/

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open TauCeti JainFirst.NativeInterface JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem capJ_mul_self (J : AlmostComplexStructure V) : capJ J * capJ J = -1 :=
  J.toContinuousLinearMap_mul_self

/-- **T-k in the interface form.** -/
theorem transportK : TransportK R V := by
  unfold TransportK
  intro i _ _ J _ _ γ L δ _
  exact inputCap_transport R γ i (firstInput hn) L δ (capJ_mul_self V J)

/-- **T-ι in the interface form.** -/
theorem transportOut : TransportOut R V := by
  unfold TransportOut
  intro _ J _ _ γ L δ _
  exact outputCap_transport R γ (firstInput hn) L δ (capJ_mul_self V J)

/-- **T-J in the interface form.** -/
theorem transportFibre : TransportFibre R V := by
  unfold TransportFibre
  intro _ _ _ _ _ _ _ _ γ γ' A hA hγ i L δ _
  exact inputCap_fibre_transport R γ γ' A hA hγ i L δ

end JainFirst.Unconditional.Polygon.Caps.Degree
