module

public import JainFirst.Unconditional.NativeTrineEquationPassage.Consumer

/-!
# Independent expanded-contract check

The original blueprint action is checked below with the conclusion of
`PrincipalLimit` expanded. In particular, its equation, two boundary
conditions and every chart derivative concern the caller's literal limit
and translated source sequence, with no second subsequence or datum.
This consumer is a verification root, not an additional blueprint action.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineEquationPassage.Check

open JainFirst.Floer JainFirst.Pairwise.TrineAmbient JainFirst.StripCompactness
  JainFirst.Unconditional.EquationPassage

set_option autoImplicit false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

theorem original_action_expanded {epsilon : ℝ}
    (F : TrineKleinHilbertHeightFamily epsilon) (aL : JainFirst.Analysis.HilbertParameters) :
    ∃ eta > (0 : ℝ),
      ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
        (u : ℕ → Strip (F.data aL) input output) (c : ℕ → ℝ) (Z : Finset ℂ),
        WindowEnergySmall eta (fun m ↦ (u m).longitudinalShift (c m)) Z →
          ∀ v : ℂ → TrineProduct,
            TendstoLocallyUniformlyOn
              (fun m ↦ ((u m).longitudinalShift (c m)).complexMap) v atTop
              (complexStrip \ (Z : Set ℂ)) →
            TendstoLocallyUniformlyOn
              (fun m ↦ ((u m).longitudinalShift (c m)).complexMap) v atTop
              (complexStrip \ (Z : Set ℂ)) ∧
            ContMDiffOn 𝓘(ℝ, ℂ) I₃ ∞ v (complexStrip \ (Z : Set ℂ)) ∧
            (∀ z ∈ Floer.openStrip, Complex.equivRealProdCLM.symm z ∉ (Z : Set ℂ) →
              FloerEquationAt (F.data aL) v z) ∧
            (∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 0 → v z ∈ globalTrine) ∧
            (∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 1 → v z ∈ globalEquators) ∧
            ∀ (p : TrineProduct) (k : ℕ), TendstoLocallyUniformlyOn
              (fun m ↦ iteratedFDerivWithin ℝ k
                (extChartAt I₃ p ∘ ((u m).longitudinalShift (c m)).complexMap) complexStrip)
              (iteratedFDerivWithin ℝ k (extChartAt I₃ p ∘ v) complexStrip) atTop
              ((complexStrip \ (Z : Set ℂ)) ∩ v ⁻¹' (extChartAt I₃ p).source) := by
  obtain ⟨eta, heta, h⟩ := retained_principalEquationPassage F aL
  refine ⟨eta, heta, ?_⟩
  intro input output u c Z hwin v hval
  exact h input output u c Z hwin v hval

end JainFirst.Unconditional.NativeTrineEquationPassage.Check

/-- info: 'JainFirst.Unconditional.NativeTrineEquationPassage.Check.original_action_expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeTrineEquationPassage.Check.original_action_expanded
