module

public import JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy
public import JainFirst.Unconditional.ContinuationRemovable.CompactRemovedLevelsPaper
import all JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore

/-!
# Remove the original marks at a finite compact neck

The centre has clock zero on the given subsequence. The map is kept on the
entire physical strip outside the original marks, with the original two
constant labels. This statement does not assert any chord at either end.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open Floer JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuation CompactHomotopySmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

local notation "R2" => (ℝ × ℝ)

variable {E : Type} [Fintype E]

/-- Supply precisely the native punctured input and its removal at the
same limit datum. Neither the finite set nor the selected parameter changes. -/
theorem finite_held_profile_removal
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
    (hL : CompactRemovalBraneAt low) (hU : CompactRemovalBraneAt high) :
    NativePunctureRemovalInput (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) (fun _ ↦ high) univ Z v ∧
    ∃ w : R2 → Dart E → UnitSphere,
      NativePunctureRemovalOutcome (selectedCompactRelativeData Qf Qr bf br τ c)
        (fun _ ↦ low) (fun _ ↦ high) univ Z v w := by
  have hEnergy := finite_held_profile_energy Qf Qr bf br c
    (T := T) (low := low) (high := high) (x := x) (y := y) u hT h hK
  obtain ⟨hc,hm,_,hj,he,hlo,hhi⟩ := h
  have hin : NativePunctureRemovalInput (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) (fun _ ↦ high) univ Z v := by
    refine ⟨hc.1,isCompact_univ,hj.1,?_,?_,?_,hm,hEnergy⟩
    · intro q hq
      exact ContinuationRemovable.localContinuationEquation_of_complexLinear
        (D := selectedCompactRelativeData Qf Qr bf br τ c) (v := v) (z := q) (he q hq)
    · intro t htz
      exact hlo (t,0) ⟨⟨le_rfl,zero_le_one⟩,htz⟩ rfl
    · intro t htz
      exact hhi (t,1) ⟨⟨zero_le_one,le_rfl⟩,htz⟩ rfl
  obtain ⟨L,hML,hBL,hCL,hLagL,hrL⟩ := hL
  obtain ⟨U,hMU,hBU,hCU,hLagU,hrU⟩ := hU
  let _ := hML
  let _ := hMU
  let _ := hBL
  let _ := hBU
  let _ := hCL
  let _ := hCU
  have hcL : IsClosed low := by
    rw [← hrL]
    exact (isCompact_range hLagL.isImmersion.contMDiff.continuous).isClosed
  have hcU : IsClosed high := by
    rw [← hrU]
    exact (isCompact_range hLagU.isImmersion.contMDiff.continuous).isClosed
  exact ⟨hin,exists_fixed_compact_sphere_removal_outcome hLagL hLagU hrL hrU hcL hcU hin⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_removal
