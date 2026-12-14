module

public import JainFirst.Unconditional.FirstTorusOrder.Order
public import JainFirst.Pairwise.VertexInvariantQuadratic

/-! The selected split diagonal has the invariant numerator at each original vertex. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedVertexQuadratic

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

set_option quotPrecheck false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4096

open JainFirst.Unconditional.FirstTorusOrder JainFirst.Pairwise.GenericCirculation
  JainFirst.Pairwise.VertexQuadratic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (hb : G.Bridgeless) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
  [rigid : ∀ i o : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true),
    Fintype (IsolatedStrip i o)]

def incident (v : V) (i : Fin 3) : (Coeff E)ˣ := circulation G hb (φ v i).val.1

def Alternative : Prop :=
  ∀ v,
    let x := incident G hb φ v
    (x 0).val * (x 1).val * (x 2).val * diagonal F a x ∈
      ({0, (x 0).val ^ 2 + (x 0).val * (x 1).val + (x 1).val ^ 2} : Set (Coeff E))

theorem numerator
    (hs : ∃ c d : Fin 3 → ZMod 2, ∀ x : Fin 3 → (Coeff E)ˣ,
      diagonal F a x = sixTerms c d (x 0 : Coeff E) (x 1) (x 2))
    (hi : Invariant G φ F a (circulation G hb)) :
    Alternative G hb φ F a := by
  obtain ⟨c,d,he⟩ := hs
  intro v
  let x := incident G hb φ v
  have hh (t : Bool) : diagonal F a x = diagonal F a (x ∘ transposition t) := hi v t
  have hs₀ := (he x).symm.trans ((hh false).trans (he _))
  have hs₁ := (he x).symm.trans ((hh true).trans (he _))
  have h₀ : (x 0 : Coeff E) + x 1 = x 2 := by
    have hc : ∑ j, (x j : Coeff E) = 0 := circulation_vertex G hb v (φ v)
    rw [Fin.sum_univ_three] at hc
    simpa only [CharTwo.neg_eq] using (add_eq_zero_iff_eq_neg.mp hc)
  change (x 0).val * (x 1).val * (x 2).val * diagonal F a x ∈ _
  rw [he]
  exact invariant_quadratic c d (x 0).ne_zero (x 1).ne_zero (x 2).ne_zero h₀ hs₀ hs₁

end JainFirst.Unconditional.SelectedVertexQuadratic
