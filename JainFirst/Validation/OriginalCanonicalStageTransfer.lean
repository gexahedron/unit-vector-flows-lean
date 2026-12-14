module

public import JainFirst.Pairwise.RawGenericFiniteEndpoint
public import JainFirst.Pairwise.NativeGraphModuli

/-! The original count endpoint with the edge implication, not chosen retract data. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer Floer.SplitProduct GraphCoefficients TwoBlockAcyclicity

set_option autoImplicit false

/-- One ordinary family on the complete chord and isolated-orbit fibres. At every
stage the exponent is the original graph evaluation for the same incidence order.
The only comparison input is the implication on these two actual operators. -/
def CanonicalStageTransfer {V E : Type} [Fintype E] (G : Graph V E) (hb : G.Bridgeless) : Prop :=
  ∃ (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (D : Finset E → StripData (sphereProductForm (Dart E)))
    (chords : ∀ s, Fintype (HamiltonianChord (D s) G.vertexConstraint (edgeStage s)))
    (rigid : ∀ s (x y : HamiltonianChord (D s) G.vertexConstraint (edgeStage s)),
      Fintype (IsolatedStrip x y)),
    let stage := fun s ↦ canonicalStageCounts G φ s (D s) (chords s) (rigid s)
    let f := GenericCirculation.circulation G hb
    Nonempty (stage ∅).Gen ∧
    (stage ∅).matrixOver f = 0 ∧
    (∀ s (e : E), e ∉ s →
      Acyclic ((stage (insert e s)).differentialOver f) →
      Acyclic ((stage s).differentialOver f)) ∧
    (¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
      ∀ t x, (stage Finset.univ).datum.hamiltonian (t, x) = 0)

/-- Propagate failure of the kernel inclusion to the full edge set and use the
original terminal Hamiltonian convention. No square identity is required. -/
theorem CanonicalStageTransfer.intersection {V E : Type} [Fintype E]
    {G : Graph V E} {hb : G.Bridgeless} (h : CanonicalStageTransfer G hb) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨φ, D, chords, rigid, hdata⟩ := h
  let stage := fun s ↦ canonicalStageCounts G φ s (D s) (chords s) (rigid s)
  let f := GenericCirculation.circulation G hb
  obtain ⟨hne, hz, step, hfinal⟩ := hdata
  have failAt (s : Finset E) : ¬ Acyclic ((stage s).differentialOver f) := by
    induction s using Finset.induction_on with
    | empty =>
      have hzero : (stage ∅).matrixOver f = 0 := hz
      have hd : (stage ∅).differentialOver f = 0 := by
        simp [StageCounts.differentialOver, hzero]
      intro hA
      obtain ⟨z, hEq⟩ := hA (fun _ ↦ 1) (by simp [hd])
      obtain ⟨x⟩ := hne
      have hx := congrFun hEq x
      simp [hd] at hx
    | insert e s he ih =>
      exact fun hA ↦ ih (step s e he hA)
  by_contra hn
  have empty : IsEmpty (stage Finset.univ).Gen := ⟨fun x ↦ hn (by
    rw [← edgeStage_univ]
    exact (nonempty_chord_iff_of_zero_hamiltonian (hfinal hn)).mp ⟨x⟩)⟩
  let _ := empty
  exact failAt Finset.univ (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)

/-- Apply the existing reductions to the same canonical stage counts, assuming
their construction on each nonempty loopless cubic bridgeless graph. -/
theorem jainFirstConjecture_of_canonicalStageTransfer
    (h : ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
      G.Loopless → G.Cubic → ∀ hb : G.Bridgeless, CanonicalStageTransfer G hb) :
    JainFirstConjecture := by
  apply jainFirst_of_small
  intro V E _ _ G hb
  apply G.exists_unitFlow_of_cubic hb
  intro V E _ _ G hl hc hb
  cases isEmpty_or_nonempty E with
  | inl he =>
    let _ := he
    exact ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun _ ↦ by simp [Graph.divergence]⟩
  | inr he =>
    let _ := he
    exact G.sphereIntersection_iff.mp (h G hl hc hb).intersection

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.CanonicalStageTransfer.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CanonicalStageTransfer.intersection

/-- info: 'JainFirst.Pairwise.jainFirstConjecture_of_canonicalStageTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.jainFirstConjecture_of_canonicalStageTransfer
