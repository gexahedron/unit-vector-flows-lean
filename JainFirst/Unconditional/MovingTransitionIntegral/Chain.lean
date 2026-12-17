module

public import JainFirst.Unconditional.MovingTransitionIntegral.Window
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! Endpoint cancellation on a matched chain. The clock of a constant intermediate graph may equal one. -/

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


variable {σ₀ σ₁ : ℝ → ℝ} {n : ℕ}

def endFn (A : StripData form) (t : ℝ) (x : M) : ℝ := A.hamiltonian (t,x)

def Leg (A : StripData form) (D : ContinuationData form) (ρ : ℝ → ℝ) (l r : ℝ) : Prop :=
  ContDiff ℝ 1 ρ ∧ ∃ R : ℝ, ClockEnds ρ R l r ∧ D.CylindricalEnds R (endFn A) (endFn A)

def Flat (A : StripData form) (D : ContinuationData form) (ρ : ℝ → ℝ) (l r : ℝ) : Prop :=
  D = ContinuationData.ofStripData A ∧ (∀ s, ρ s = l) ∧ r = l

theorem Flat.leg {A : StripData form} {ρ : ℝ → ℝ} {l r : ℝ}
    (h : Flat A D ρ l r) : Leg A D ρ l r := by
  obtain ⟨rfl,hρ,rfl⟩ := h
  rw [funext hρ]
  exact ⟨contDiff_const, 1, ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,fun _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩

theorem Flat.zero {A : StripData form} {ρ : ℝ → ℝ} {l r : ℝ}
    (h : Flat A D ρ l r) (π : Projection) (σ₀ σ₁ : ℝ → ℝ) (w : Plane → M) :
    termAt π σ₀ σ₁ ρ D w = 0 := by
  obtain ⟨rfl,hρ,rfl⟩ := h
  unfold termAt
  have he : ∀ z x, (ContinuationData.ofStripData A).hamiltonian (z,x) = endFn A z.2 x :=
    fun _ _ ↦ rfl
  rw [funext hρ,(ContinuationData.ofStripData A).integral_curvature_eq_zero_of_fixed_hamiltonian he]
  simp

variable [FiniteDimensional ℝ E]

theorem Leg.correction {A : StripData form} {ρ : ℝ → ℝ} {l r : ℝ}
    (h : Leg A D ρ l r) (hω : form.IsNondegenerate) (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (u : ContinuationStrip D lower upper input output) :
    u.energy - collaredArea π σ₀ σ₁ ρ u =
      endpoint π σ₀ σ₁ r (endFn A) input - endpoint π σ₀ σ₁ l (endFn A) output +
        termAt π σ₀ σ₁ ρ D (stripMap u.map) := by
  obtain ⟨hs,R,hw,he⟩ := h
  exact correction_eq hω π h₀ h₁ hs hw he A.hamiltonian.contMDiff.continuous
    A.hamiltonian.contMDiff.continuous u

/-- All full paths and graph labels at adjacent ends are literally shared. -/
theorem matched (hω : form.IsNondegenerate) (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    {A : StripData form}
    {data : Fin n → ContinuationData form} {ρ : Fin n → ℝ → ℝ}
    {lo hi : Fin n → ChordInterval → Set M}
    {path : Fin (n+1) → PathM} {t : Fin (n+1) → ℝ}
    (u : ∀ i : Fin n, ContinuationStrip (data i) (lo i) (hi i) (path i.succ) (path i.castSucc))
    (h : ∀ i, Leg A (data i) (ρ i) (t i.castSucc) (t i.succ))
    {F : ℕ → ContinuationData form} {θ : ℕ → ℝ → ℝ}
    {L U : ℕ → ChordInterval → Set M} {b : ℝ}
    (v : ∀ m : ℕ, ContinuationStrip (F m) (L m) (U m) (path (Fin.last n)) (path 0))
    (hw : ∀ m, Leg A (F m) (θ m) b b)
    (hstart : t 0 = b) (hfinish : t (Fin.last n) = b)
    (ht : Tendsto (fun m ↦ termAt π σ₀ σ₁ (θ m) (F m) (stripMap (v m).map)) atTop
      (𝓝 (∑ i, termAt π σ₀ σ₁ (ρ i) (data i) (stripMap (u i).map)))) :
    Tendsto (fun m ↦ (v m).energy - collaredArea π σ₀ σ₁ (θ m) (v m)) atTop
      (𝓝 (∑ i, ((u i).energy - collaredArea π σ₀ σ₁ (ρ i) (u i)))) := by
  let a (i : Fin (n+1)) := endpoint π σ₀ σ₁ (t i) (endFn A) (path i)
  let c (i : Fin n) := termAt π σ₀ σ₁ (ρ i) (data i) (stripMap (u i).map)
  have he : ∑ i, ((u i).energy - collaredArea π σ₀ σ₁ (ρ i) (u i)) =
      a (Fin.last n) - a 0 + ∑ i, c i := by
    calc
      _ = ∑ i : Fin n, (a i.succ - a i.castSucc + c i) :=
        Finset.sum_congr rfl fun i _ ↦ (h i).correction hω π h₀ h₁ (u i)
      _ = _ := by rw [Finset.sum_add_distrib, adjacent_sum]
  rw [he]
  refine (ht.const_add (a (Fin.last n) - a 0)).congr' (Eventually.of_forall fun m ↦ ?_)
  dsimp only [a]
  rw [hstart,hfinish]
  exact ((hw m).correction hω π h₀ h₁ (v m)).symm


end JainFirst.Unconditional.MovingTransitionIntegral
