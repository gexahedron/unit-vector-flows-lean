module

public import JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval
public import JainFirst.Validation.OriginalCompactFiniteHeldActualCollars
public import JainFirst.Unconditional.ContinuationChordMatching.Complete

/-!
# One completed finite central level

The same two branes feed removal and both ends of the relative equation.
The native strip has input at the positive end and output at the negative
end. The limit labels need not be the outer labels of the original sequence.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData Pairwise.NativeRelativeContinuation
  ContinuationRemovable ContinuationChordEnds ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

local notation "R2" => (ℝ × ℝ)

variable {E : Type} [Fintype E]

/-- At the held relative parameter, recover complete A chords and a native
strip equal to the selected limit off its original marks, including on both
rails. Retain the same filling, read on the whole closed strip. -/
theorem finite_held_profile_central_strip
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    {T : ℕ → ℝ} {low high : Set (Dart E → UnitSphere)}
    {x y : ℕ → C(ChordInterval,(Dart E → UnitSphere))}
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {σ : ℕ → ℕ} {τ δ K : ℝ} {Z : Finset R2} {v : R2 → Dart E → UnitSphere}
    (hT : Tendsto (T ∘ σ) atTop (𝓝 τ))
    (h : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ δ K σ (fun _ ↦ 0) (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) Z v)
    (hK : ∀ n, (u n).energy ≤ K)
    (hTnn : ∀ n, 0 ≤ T n)
    {L₀ L₁ : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    [L₀.model.Boundaryless] [IsManifold L₀.model ∞ L₀.carrier]
    [L₁.model.Boundaryless] [IsManifold L₁.model ∞ L₁.carrier]
    [CompactSpace L₀.carrier] [CompactSpace L₁.carrier]
    (hLag₀ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      L₀.model L₀.embedding)
    (hLag₁ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      L₁.model L₁.embedding)
    (hl : L₀.support = low) (hh : L₁.support = high)
    (hreg : EndpointRegime (sphereProductForm_isSymplectic (Dart E)) A L₀ L₁) :
    ∃ (i o : HamiltonianChord A low high)
      (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br τ c)
        (fun _ ↦ low) (fun _ ↦ high) i.val o.val),
      (∀ q ∈ Floer.closedStrip \ (Z : Set R2), stripMap w.map q = v q) ∧
      ∃ f : R2 → Dart E → UnitSphere,
        NativePunctureRemovalOutcome (selectedCompactRelativeData Qf Qr bf br τ c)
          (fun _ ↦ low) (fun _ ↦ high) univ Z v f ∧
        ∀ q ∈ Floer.closedStrip, stripMap w.map q = f q := by
  have hτ : τ ∈ Ici (0 : ℝ) :=
    isClosed_Ici.mem_of_tendsto hT (Eventually.of_forall fun n ↦ hTnn (σ n))
  have hL : CompactRemovalBraneAt (E := E) low :=
    ⟨L₀,inferInstance,inferInstance,inferInstance,hLag₀,hl⟩
  have hU : CompactRemovalBraneAt (E := E) high :=
    ⟨L₁,inferInstance,inferInstance,inferInstance,hLag₁,hh⟩
  obtain ⟨_,f,hFill⟩ := finite_held_profile_removal Qf Qr bf br c
    (T := T) (low := low) (high := high) (x := x) (y := y) u hT h hK hL hU
  have hLLC := finite_held_limitLevelsComplete Qf Qr bf br c hτ
    (L₀ := L₀) (L₁ := L₁) hreg
    (isClosed_support_of_compactCarrier L₀ hLag₀.isImmersion.contMDiff.continuous)
    (isClosed_support_of_compactCarrier L₁ hLag₁.isImmersion.contMDiff.continuous)
    hl hh
  obtain ⟨o,i,w,hRead⟩ := complete_central_level
    (lower := fun _ ↦ low) (upper := fun _ ↦ high) hLLC hFill
  exact ⟨i,o,w,fun q hq ↦ (hRead q hq.1).trans (hFill.eq_off hq),f,hFill,hRead⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_central_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_central_strip
