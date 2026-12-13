module

public import JainFirst.Validation.OriginalCompactHeldProfileWindowMass
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite
public import JainFirst.Unconditional.ContinuationChordMatching.Energy
import all JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.ContinuationCore

/-!
# One supplied finite-neck central row

The central clock is identically zero. The same exceptional set and
native completion are kept, with both full outer-A chord labels. This
does not construct the completion or identify any exterior levels.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open JainFirst.Analysis Floer JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuation CompactHomotopySmallEnergy
  ContinuationEndWindowPassage Extraction.SmallEnergy ContinuationCentralEquationPassage
  ContinuationChordEnds ContinuationRemovable EquationPassage JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 400000

local notation "R2" => (ℝ × ℝ)
variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)

/-- Local mass on a compact window of the completed central solution,
including the case τ = 0. The supplied profile and completion agree on
the full closed strip outside Z, not merely almost everywhere on W. -/
theorem finite_held_completed_window_mass
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    {T : ℕ → ℝ} {low high : Set Target} {x y : ℕ → C(ChordInterval,Target)}
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {σ : ℕ → ℕ} {τ δ K : ℝ} {Z : Finset R2} {v : R2 → Target}
    (hT : Tendsto (T ∘ σ) atTop (𝓝 τ))
    (h : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ δ K σ (fun _ ↦ 0) (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) Z v)
    (i o : HamiltonianChord A low high)
    (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) (fun _ ↦ high) i.val o.val)
    (offZ : ∀ q ∈ Floer.closedStrip \ (Z : Set R2), stripMap w.map q = v q)
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ Floer.closedStrip \ (Z : Set R2)) :
    Tendsto (fun n ↦ ∫ q in W,
        continuationDensity (selectedCompactRelativeData Qf Qr bf br (T (σ n)) c)
          (u (σ n)).map q) atTop
      (𝓝 (∫ q in W, continuationDensity
        (selectedCompactRelativeData Qf Qr bf br τ c) w.map q)) := by
  let D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c
  let D₀ := selectedCompactRelativeData Qf Qr bf br τ c
  have hc : CoefficientLimit (D ∘ σ) (fun _ ↦ 0) D₀ := by
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hlim := finite_limit Qf Qr bf br c hT h0
    rw [translated_zero] at hlim
    exact hlim
  have hmass := compact_profile_window_mass (D := D) (D' := D₀) (low := low) (high := high)
    (x := x) (y := y) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u h hc hW hWS
  have heq : (∫ q in W, continuationDensity D₀ w.map q) =
      ∫ q in W, continuationLimitDensity D₀ v q := by
    have hopen : IsOpen ((Floer.openStrip : Set R2) \ (Z : Set R2)) :=
      (isOpen_Ioo.preimage continuous_snd).sdiff Z.finite_toSet.isClosed
    refine setIntegral_congr_ae hW.measurableSet ?_
    filter_upwards [closedStrip_ae_le_openStrip (S := W) (fun q hq ↦ (hWS hq).1)]
      with q hq hqW
    have ho : q ∈ Floer.openStrip \ (Z : Set R2) := ⟨hq hqW,(hWS hqW).2⟩
    have hev : stripMap w.map =ᶠ[𝓝 q] v :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds ho)
        fun y hy ↦ offZ y ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
    rw [continuationDensity_eq_continuationRawDensity, continuationRawDensity_congr hev,
      JainFirst.Unconditional.ContinuationChordMatching.continuationRawDensity_eq_local D₀ v q]
    exact (continuationLimitDensity_eq_native D₀ v q).symm
  rw [← heq] at hmass
  simpa only [Prod.mk_zero_zero, add_zero] using hmass

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_completed_window_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_completed_window_mass
