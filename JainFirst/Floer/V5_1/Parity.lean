module

public import JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5.Counts
import all JainFirst.FloerCountData
import all JainFirst.Floer.ModuliCount

/-!
# Count parity from the actual native index

A nonzero class count has a native rigid representative. Its quotient index is zero
by the regularity card. The index grading on that same operator then gives the parity
of the count. This closes the bookkeeping implication; it proves no analytic input.
-/

public noncomputable section

open TauCeti
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V5_1

open V5

/-- All-orbit realization, regularity and actual index grading imply count parity. -/
theorem countParity_of_nativeIndex
    {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : TorusPlacement E}
    (D : HybridFloerGeometry G g) (H : InteriorHamiltonians (E := E))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))
    (P : CountPresentation D) (fR : RigidFiniteness D P)
    (A : NativeAnalyticData D H φ F)
    (hnative : NativeCounts D H φ F P) (hreg : Regularity D H φ F A)
    (hindex : IndexGrading D H φ F A) : CountParity D P fR := by
  intro n X x z hcoeff
  cases n with
  | zero => exact (hcoeff rfl).elim
  | succ n =>
    let := fR n X x z
    have hn : Nonempty (P.rigid n X x z) := by
      by_contra hn
      let : IsEmpty (P.rigid n X x z) := ⟨fun u ↦ hn ⟨u⟩⟩
      apply hcoeff
      change modTwoClassCount (P.relClass n X x z) = 0
      simp [modTwoClassCount]
    obtain ⟨u⟩ := hn
    obtain ⟨e, _⟩ := hnative.2 n X x z
    obtain ⟨v, _hv, hg, _hs, hz⟩ := hreg.1 n X x z (e u).val (e u).property
    have hi := hindex.2 n X x z v hg
    rw [hz, Int.cast_zero] at hi
    linear_combination hi

end JainFirst.Floer.V5_1
