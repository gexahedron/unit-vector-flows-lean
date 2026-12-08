module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ShiftedConcentration
public import JainFirst.Unconditional.ContinuationEndWindowPassage.SelectedTargets
public import JainFirst.Unconditional.ContinuationData.Interfaces

/-! Exact autonomous end limits for the original compact fixed-boundary
continuation member. Each end uses its own unchanged Hamiltonian, full chords
and branes. The translated source windows retain the original energy. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open ContinuationEndWindowPassage Floer Floer.V4 JainFirst.Analysis ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [Fintype E]

local notation "R2" => (ℝ × ℝ)
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)

/-- In each exact collar the original continuation coefficients are precisely
the corresponding autonomous datum; the labels are the original fixed branes. -/
theorem compact_selected_exact_endpoint_ray
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) {L₀ L₁ : Set X} (positive : Bool) :
    (if positive then Ici (1 : ℝ) else Iic 0) ⊆
      exactEndpointLocus (F.family.data b) (if positive then Ppos else Pneg)
        (fun _ ↦ L₀) (fun _ ↦ L₁) L₀ L₁ := by
  intro r hr
  cases positive with
  | false =>
    change r ≤ 0 at hr
    let h := F.family.exact_negative b
    exact ⟨h.hamiltonian r hr, h.complexStructure r hr, rfl, rfl⟩
  | true =>
    change 1 ≤ r at hr
    let h := F.family.exact_positive b
    exact ⟨h.hamiltonian r hr, h.complexStructure r hr, rfl, rfl⟩

/-- From one bounded-energy sequence of original compact continuation strips
and a longitudinal shift escaping either way, extract a finite genuine
concentration set and an exact autonomous window limit on the same
subsequence. The retained physical Hamiltonian need not be zero. Every
positive concentration threshold below the local endpoint cap is permitted. -/
theorem compact_selected_escaping_limits
    {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) {L₀ L₁ : Set X}
    (hj₀ : ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate).IsLagrangianEmbedding I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate).IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (hr₀ : range j₀ = L₀) (hr₁ : range j₁ = L₁) (positive : Bool) :
    ∃ δ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
        (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
        (a : ℕ → ℝ), Tendsto a atTop (if positive then atTop else atBot) →
        ∀ {A : ℝ}, (∀ n, (u n).energy ≤ A) →
        ∃ (σ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → X),
          StrictMono σ ∧ (↑Z : Set R2) ⊆ closedStrip ∧ (Z.card : ℝ) * ε ≤ A ∧
          (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
            ε ≤ ∫ q in relativeBall z r,
              continuationDensity (F.family.data b) (u (σ n)).map (q + (a (σ n),0))) ∧
          NativeEscapingLimit (if positive then Ppos else Pneg) L₀ L₁ univ
            (fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))) Z v := by
  let P := if positive then Ppos else Pneg
  obtain ⟨δ,hδ,hEnd⟩ := sphereProduct_endpoint_window_passage (Dart E) j₀ j₁
    hr₀ hr₁ P hj₀ hj₁ hc₀ hc₁ (isCompact_univ : IsCompact (univ : Set X))
  refine ⟨δ,hδ,?_⟩
  intro ε hε hεδ input output u a ha A hA
  have hEnd' : EscapingEndpointPassageAt P L₀ L₁ univ ε := by
    intro D' lower' upper' input' output' w a' Z hw hEx hSmall
    apply hEnd w a' Z hw hEx
    intro z hz
    obtain ⟨r,hr,hE⟩ := hSmall z hz
    exact ⟨r,hr,hE.mono fun _ hn ↦ hn.trans_le hεδ⟩
  have hRay : (if positive then Ici (if positive then (1 : ℝ) else 0) else
      Iic (if positive then (1 : ℝ) else 0)) ⊆
        exactEndpointLocus (F.family.data b) P (fun _ ↦ L₀) (fun _ ↦ L₁) L₀ L₁ := by
    cases positive with
    | false =>
      simpa only [P, Bool.false_eq_true, ite_false] using
        compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b false
    | true =>
      simpa only [P, ite_true] using
        compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b true
  exact escaping_concentration_and_endpoint_limit hε hEnd' u a hA
    (fun _ ↦ mapsTo_univ _ _) (eventually_exact_endpoint_windows_of_escape positive hRay ha)

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_exact_endpoint_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_exact_endpoint_ray

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_escaping_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_escaping_limits
