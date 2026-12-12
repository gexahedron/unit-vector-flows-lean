module

public import JainFirst.Unconditional.MovingTransitionIntegral.Long
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! The ordered chain at infinite neck, with the original middle primitive. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Unconditional.MovingTransitionIntegral

open Floer Floer.FixedTransition Floer.PlanarGraphContinuation
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Plane" => ℝ × ℝ
local notation "PathM" => C(ChordInterval, M)
local notation "Projection" => C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯


open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuationCurvature Pairwise.NativeCylindricalSelectedComparison

local notation "Λ" => HilbertParameters

variable {A : StripData form} {O K : Set M}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bfirst bsecond : Λ) (c : Λ × Λ)

variable [FiniteDimensional ℝ E] {σ₀ σ₁ : ℝ → ℝ} {T : ℕ → ℝ} {t : ℝ}
  {n : ℕ} {data : Fin n → ContinuationData form} {ρ : Fin n → ℝ → ℝ}
  {lo hi : Fin n → ChordInterval → Set M} {path : Fin (n+1) → C(ChordInterval,M)}
  {L U : ℕ → ChordInterval → Set M}

theorem infinite_chain (hω : form.IsNondegenerate) (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (d : Bool) (hn : ∀ m, 0 ≤ T m)
    (v : ∀ m, ContinuationStrip (translatedData Kfirst Ksecond bfirst bsecond (T m) c)
      (L m) (U m) (path (Fin.last n)) (path 0))
    {C : Set M} (hC : IsCompact C) (hc : ∀ m, MapsTo (stripMap (v m).map) closedStrip C)
    (u : ∀ i : Fin n, ContinuationStrip (data i) (lo i) (hi i) (path i.succ) (path i.castSucc))
    (hT : Tendsto T atTop atTop) (j k : Fin n) (hjk : j < k)
    (hj : data j = Kfirst.data bfirst) (hj' : ρ j = single d)
    (hk : data k = Ksecond.data bsecond) (hk' : ρ k = single (!d))
    (hrest : ∀ i, i ≠ j → i ≠ k →
      Flat A (data i) (ρ i) (label d j k i.castSucc) (label d j k i.succ))
    {Z Y : Set Plane} (hZ : Z.Finite) (hY : Y.Finite)
    (hp : ∀ z ∈ closedStrip, z ∉ Z →
      Tendsto (fun m ↦ stripMap (v m).map (z + (-T m,0))) atTop (𝓝 (stripMap (u j).map z)))
    (hm : ∀ z ∈ closedStrip, z ∉ Y →
      Tendsto (fun m ↦ stripMap (v m).map (z + (T m,0))) atTop (𝓝 (stripMap (u k).map z))) :
    Tendsto (fun m ↦ (v m).energy - collaredArea π σ₀ σ₁ (roundClock d (T m)) (v m)) atTop
      (𝓝 (∑ i, ((u i).energy - collaredArea π σ₀ σ₁ (ρ i) (u i)))) := by
  have hleg (i : Fin n) :
      Leg A (data i) (ρ i) (label d j k i.castSucc) (label d j k i.succ) := by
    by_cases h : i = j
    · rw [h,hj,hj']
      simp only [label,Fin.val_castSucc,Fin.val_succ,ite_eq_right (by omega : ¬ (j.val < j.val ∧ j.val ≤ k.val)),
        ite_eq_left (by omega : j.val < j.val+1 ∧ j.val+1 ≤ k.val)]
      exact single_leg Kfirst bfirst d
    by_cases h' : i = k
    · rw [h',hk,hk']
      simp only [label,Fin.val_castSucc,Fin.val_succ,ite_eq_left (by omega : j.val < k.val ∧ k.val ≤ k.val),
        ite_eq_right (by omega : ¬ (j.val < k.val+1 ∧ k.val+1 ≤ k.val))]
      simpa only [Bool.not_not] using single_leg Ksecond bsecond (!d)
    exact (hrest i h h').leg
  have ha : label d j k 0 = side d := by simp [label]
  have hb : label d j k (Fin.last n) = side d := by
    simp only [label,Fin.val_last]
    exact ite_eq_right (by omega)
  refine matched hω π h₀ h₁ (t := label d j k) (θ := fun m ↦ roundClock d (T m))
    u hleg v (fun m ↦ round_leg Kfirst Ksecond bfirst bsecond c d (hn m)) ha hb ?_
  let f (i : Fin n) := termAt π σ₀ σ₁ (ρ i) (data i) (stripMap (u i).map)
  have he : ∑ i, f i = termAt π σ₀ σ₁ (single d) (Kfirst.data bfirst) (stripMap (u j).map) +
      termAt π σ₀ σ₁ (single (!d)) (Ksecond.data bsecond) (stripMap (u k).map) := by
    rw [two_terms f hjk (fun i a b ↦ (hrest i a b).zero π σ₀ σ₁ (stripMap (u i).map))]
    exact congrArg₂ (· + ·)
      (congrArg₂ (fun r D' ↦ termAt π σ₀ σ₁ r D' (stripMap (u j).map)) hj' hj)
      (congrArg₂ (fun r D' ↦ termAt π σ₀ σ₁ r D' (stripMap (u k).map)) hk' hk)
  change Tendsto _ _ (𝓝 (∑ i, f i))
  rw [he]
  exact long_limit Kfirst Ksecond bfirst bsecond c π h₀ h₁ d hT
    (fun m ↦ stripMap (v m).map) _ _ (fun m ↦ (v m).continuous_stripMap) hC hc hZ hY hp hm


end JainFirst.Unconditional.MovingTransitionIntegral
