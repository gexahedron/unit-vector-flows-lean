module

public import JainFirst.Unconditional.FirstTorusOrder.Degree
public import JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation
import all JainFirst.Pairwise.NativeGraphBackground
import all JainFirst.Pairwise.NativeCylindricalEndCoefficients
import all JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation

/-! A common auxiliary endpoint has literally the same weight for both incidence orders. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Unconditional.FirstTorusOrder

open JainFirst.Pairwise JainFirst.Pairwise.NativeTrineWeights
  JainFirst.Pairwise.NativeTorusWeights JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.CanonicalDoubleWeights JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ


variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ ψ : ∀ v, Fin 3 ≃ G.Incident v)


open JainFirst.Unconditional.ContinuationBoundaryWeights
  JainFirst.Floer JainFirst.Floer.V4

theorem same_label (j : Option (Finset E)) :
    labelDegrees G φ j = labelDegrees G ψ j := by
  cases j
  · exact same_degrees G φ ψ
  rfl

theorem same_brane (j : Option (Finset E)) : branes G φ j = branes G ψ j := by
  unfold branes
  congr 1
  exact same_label G φ ψ j

variable [DecidableEq E] {r : ℝ} (hR : 0 < r) (small : r < 1 / 8) (edge : E)

theorem same_end_branes :
    nativeTraceEndBranes G φ hR small edge = nativeTraceEndBranes G ψ hR small edge := by
  funext j
  cases j with
  | none => exact same_brane G φ ψ none
  | some i =>
    obtain ⟨s,b⟩ := i
    cases b
    · exact same_brane G φ ψ (some s)
    simp only [nativeTraceEndBranes,nativeTraceEndUpperBrane,same_brane G φ ψ (some s)]

theorem same_character (i : Finset E × Bool) {k : Type} [Field k] (f : E → kˣ) :
    compactPhysicalClassWeight G φ hR small edge i f rfl =
      compactPhysicalClassWeight G ψ hR small edge i f rfl := by
  funext B
  unfold compactPhysicalClassWeight nativeTraceEndPolygonDegrees
  rw [same_end_branes G φ ψ hR small edge]

end JainFirst.Unconditional.FirstTorusOrder
