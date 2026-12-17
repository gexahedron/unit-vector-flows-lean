module

public import JainFirst.Unconditional.MovingTransitionIntegral.Finite
public import JainFirst.Unconditional.MovingTransitionIntegral.Infinite
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! Passage of energy minus collared area on a single matched extraction. -/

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

variable {T : ℕ → ℝ} {L U : ℕ → ChordInterval → Set M}

def OnExtraction (π : Projection) (σ₀ σ₁ : ℝ → ℝ) (d : Bool)
    (v : ∀ m, ContinuationStrip (translatedData Kfirst Ksecond bfirst bsecond (T m) c)
      (L m) (U m) input output) : Prop :=
  ∀ (n : ℕ) (data : Fin n → ContinuationData form) (ρ : Fin n → ℝ → ℝ)
    {lo hi : Fin n → ChordInterval → Set M} (path : Fin (n+1) → PathM),
    path (Fin.last n) = input → path 0 = output →
    ∀ u : ∀ i : Fin n, ContinuationStrip (data i) (lo i) (hi i) (path i.succ) (path i.castSucc),
    ((∃ (t : ℝ) (j : Fin n), Tendsto T atTop (𝓝 t) ∧
        data j = translatedData Kfirst Ksecond bfirst bsecond t c ∧ ρ j = roundClock d t ∧
        (∀ i, i ≠ j → Flat A (data i) (ρ i) (side d) (side d)) ∧
        ∃ Z : Set Plane, Z.Finite ∧ ∀ z ∈ closedStrip, z ∉ Z →
          Tendsto (fun m ↦ stripMap (v m).map z) atTop (𝓝 (stripMap (u j).map z))) ∨
      (∃ j k : Fin n, j < k ∧ Tendsto T atTop atTop ∧
        data j = Kfirst.data bfirst ∧ ρ j = single d ∧
        data k = Ksecond.data bsecond ∧ ρ k = single (!d) ∧
        (∀ i, i ≠ j → i ≠ k →
          Flat A (data i) (ρ i) (label d j k i.castSucc) (label d j k i.succ)) ∧
        ∃ Z Y : Set Plane, Z.Finite ∧ Y.Finite ∧
          (∀ z ∈ closedStrip, z ∉ Z →
            Tendsto (fun m ↦ stripMap (v m).map (z + (-T m,0))) atTop (𝓝 (stripMap (u j).map z))) ∧
          (∀ z ∈ closedStrip, z ∉ Y →
            Tendsto (fun m ↦ stripMap (v m).map (z + (T m,0))) atTop (𝓝 (stripMap (u k).map z))))) →
    Tendsto (fun m ↦ (v m).energy - collaredArea π σ₀ σ₁ (roundClock d (T m)) (v m)) atTop
      (𝓝 (∑ i, ((u i).energy - collaredArea π σ₀ σ₁ (ρ i) (u i))))

theorem moving_transition_integral [FiniteDimensional ℝ E] {σ₀ σ₁ : ℝ → ℝ}
    (hω : form.IsNondegenerate) (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (d : Bool) (hn : ∀ m, 0 ≤ T m)
    (v : ∀ m, ContinuationStrip (translatedData Kfirst Ksecond bfirst bsecond (T m) c)
      (L m) (U m) input output)
    {C : Set M} (hC : IsCompact C) (hc : ∀ m, MapsTo (stripMap (v m).map) closedStrip C) :
    OnExtraction Kfirst Ksecond bfirst bsecond c π σ₀ σ₁ d v := by
  intro n data ρ lo hi path hI hO u h
  subst input output
  rcases h with ⟨t,j,hT,hj,hj',hf,Z,hZ,ht⟩ | ⟨j,k,hjk,hT,hj,hj',hk,hk',hf,Z,Y,hZ,hY,hp,hm⟩
  · exact finite_chain Kfirst Ksecond bfirst bsecond c hω π h₀ h₁ d hn v hC hc u hT j
      hj hj' hf hZ ht
  exact infinite_chain Kfirst Ksecond bfirst bsecond c hω π h₀ h₁ d hn v hC hc u hT j k hjk
    hj hj' hk hk' hf hZ hY hp hm


end JainFirst.Unconditional.MovingTransitionIntegral
