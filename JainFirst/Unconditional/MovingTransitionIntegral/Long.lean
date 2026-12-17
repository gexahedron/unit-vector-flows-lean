module

public import JainFirst.Unconditional.MovingTransitionIntegral.Limits
public import JainFirst.Unconditional.MovingTransitionIntegral.Split
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! At infinite neck the two translated source maps converge to the retained comparison levels. -/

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

variable {σ₀ σ₁ : ℝ → ℝ} {T : ℕ → ℝ}

theorem long_limit (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (d : Bool) (hT : Tendsto T atTop atTop)
    (v : ℕ → Plane → M) (u w : Plane → M)
    (hv : ∀ n, Continuous (v n))
    {C : Set M} (hC : IsCompact C) (hc : ∀ n, MapsTo (v n) closedStrip C)
    {Z Y : Set Plane} (hZ : Z.Finite) (hY : Y.Finite)
    (hp : ∀ z ∈ closedStrip, z ∉ Z →
      Tendsto (fun m ↦ v m (z + (-T m,0))) atTop (𝓝 (u z)))
    (hm : ∀ z ∈ closedStrip, z ∉ Y →
      Tendsto (fun m ↦ v m (z + (T m,0))) atTop (𝓝 (w z))) :
    Tendsto (fun m ↦ termAt π σ₀ σ₁ (roundClock d (T m))
      (translatedData Kfirst Ksecond bfirst bsecond (T m) c) (v m)) atTop
      (𝓝 (termAt π σ₀ σ₁ (single d) (Kfirst.data bfirst) u +
        termAt π σ₀ σ₁ (single (!d)) (Ksecond.data bsecond) w)) := by
  have ha := one_way_limit Kfirst bfirst π h₀ h₁ d c.1 hT
    (fun m ↦ recenter (v m) (-T m)) u (fun m ↦ recenter_continuous (hv m) _)
    hC (fun m ↦ recenter_confined (hc m) _) hZ hp
  have hb := one_way_limit Ksecond bsecond π h₀ h₁ (!d) c.2 hT
    (fun m ↦ recenter (v m) (T m)) w (fun m ↦ recenter_continuous (hv m) _)
    hC (fun m ↦ recenter_confined (hc m) _) hY hm
  refine (ha.add hb).congr' ?_
  filter_upwards [hT.eventually (eventually_ge_atTop 1)] with m h
  exact (split_terms Kfirst Ksecond bfirst bsecond c π h₀ h₁ d h (v m) (hv m)).symm

theorem two_terms {n : ℕ} (f : Fin n → ℝ) {j k : Fin n} (hj : j < k)
    (hf : ∀ i, i ≠ j → i ≠ k → f i = 0) : ∑ i, f i = f j + f k := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ j)]
  congr 1
  refine Finset.sum_eq_single_of_mem k (Finset.mem_erase.mpr ⟨hj.ne',Finset.mem_univ _⟩) ?_
  exact fun i hi hi' ↦ hf i (Finset.mem_erase.mp hi).1 hi'

/-- The graph at an intermediate chord only changes across a comparison. -/
def label (d : Bool) {n : ℕ} (j k : Fin n) (i : Fin (n+1)) : ℝ :=
  if j.val < i.val ∧ i.val ≤ k.val then side (!d) else side d

theorem label_rest (d : Bool) {n : ℕ} {i j k : Fin n} (hj : i ≠ j) (hk : i ≠ k) :
    label d j k i.succ = label d j k i.castSucc := by
  simp only [label,Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> first | rfl | omega


end JainFirst.Unconditional.MovingTransitionIntegral
