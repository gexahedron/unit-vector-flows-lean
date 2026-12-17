module

public import JainFirst.Unconditional.MovingTransitionIntegral.Limits
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! One unshifted transition at a finite limiting neck, including the identity face. -/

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

theorem finite_chain (hω : form.IsNondegenerate) (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (d : Bool) (hn : ∀ m, 0 ≤ T m)
    (v : ∀ m, ContinuationStrip (translatedData Kfirst Ksecond bfirst bsecond (T m) c)
      (L m) (U m) (path (Fin.last n)) (path 0))
    {C : Set M} (hC : IsCompact C) (hc : ∀ m, MapsTo (stripMap (v m).map) closedStrip C)
    (u : ∀ i : Fin n, ContinuationStrip (data i) (lo i) (hi i) (path i.succ) (path i.castSucc))
    (hT : Tendsto T atTop (𝓝 t)) (j : Fin n)
    (hj : data j = translatedData Kfirst Ksecond bfirst bsecond t c)
    (hj' : ρ j = roundClock d t)
    (hrest : ∀ i, i ≠ j → Flat A (data i) (ρ i) (side d) (side d))
    {Z : Set Plane} (hZ : Z.Finite)
    (ht : ∀ z ∈ closedStrip, z ∉ Z →
      Tendsto (fun m ↦ stripMap (v m).map z) atTop (𝓝 (stripMap (u j).map z))) :
    Tendsto (fun m ↦ (v m).energy - collaredArea π σ₀ σ₁ (roundClock d (T m)) (v m)) atTop
      (𝓝 (∑ i, ((u i).energy - collaredArea π σ₀ σ₁ (ρ i) (u i)))) := by
  have hleg (i : Fin n) : Leg A (data i) (ρ i) (side d) (side d) := by
    by_cases h : i = j
    · rw [h,hj,hj']
      exact round_leg Kfirst Ksecond bfirst bsecond c d (ge_of_tendsto hT (Eventually.of_forall hn))
    exact (hrest i h).leg
  refine matched hω π h₀ h₁ (t := fun _ ↦ side d) (θ := fun m ↦ roundClock d (T m))
    u hleg v (fun m ↦ round_leg Kfirst Ksecond bfirst bsecond c d (hn m)) rfl rfl ?_
  let f (i : Fin n) := termAt π σ₀ σ₁ (ρ i) (data i) (stripMap (u i).map)
  have he : ∑ i, f i = termAt π σ₀ σ₁ (roundClock d t)
      (translatedData Kfirst Ksecond bfirst bsecond t c) (stripMap (u j).map) := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ h ↦ (hrest i h).zero π σ₀ σ₁ (stripMap (u i).map))]
    exact congrArg₂ (fun r D' ↦ termAt π σ₀ σ₁ r D' (stripMap (u j).map)) hj' hj
  change Tendsto _ _ (𝓝 (∑ i, f i))
  rw [he]
  exact finite_limit Kfirst Ksecond bfirst bsecond c π h₀ h₁ d hn hT
    (fun m ↦ stripMap (v m).map) _ (fun m ↦ (v m).continuous_stripMap) hC hc hZ ht


end JainFirst.Unconditional.MovingTransitionIntegral
