module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local shift laws from an injective physical readout

A smooth candidate agreeing with actual physical shifts acquires its
local inverse and composition laws from injectivity of the physical map.
The domain records that both the initial and shifted point lie in the
chosen open coordinate neighbourhood; that neighbourhood need not be
invariant under all small shifts.
-/

public noncomputable section

open Function Metric Set Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false

variable {K M : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Restrict a smooth physical-shift candidate to its actual local-action
domain. The inverse and composition laws are conclusions of physical
injectivity, including when the coordinate space is the zero space. -/
theorem exists_localShiftDomain
    (S V : Set K) (hV : IsOpen V) (hV₀ : (0 : K) ∈ V) (hVS : V ⊆ S)
    (ε : ℝ) (hε : 0 < ε) (A : ℝ × K → K)
    (hSmooth : ContDiffOn ℝ ∞ A (ball (0 : ℝ) ε ×ˢ V))
    (hA₀ : ∀ k ∈ V, A (0, k) = k)
    (hAS : ∀ q ∈ ball (0 : ℝ) ε ×ˢ V, A q ∈ S)
    (p : K → M) (hp : InjOn p S) (shift : ℝ → M → M)
    (hShift₀ : ∀ m : M, shift 0 m = m)
    (hShiftAdd : ∀ a b : ℝ, ∀ m : M, shift a (shift b m) = shift (a + b) m)
    (hPhysical : ∀ q ∈ ball (0 : ℝ) ε ×ˢ V, p (A q) = shift q.1 (p q.2)) :
    ∃ D : Set (ℝ × K),
      D = (ball (0 : ℝ) ε ×ˢ V) ∩ A ⁻¹' V ∧ IsOpen D ∧ (0 : ℝ × K) ∈ D ∧
        (∀ k ∈ V, (0, k) ∈ D) ∧ (∀ k ∈ V, A (0, k) = k) ∧
        (∀ q ∈ D, A q ∈ V) ∧ ContDiffOn ℝ ∞ A D ∧
        (∀ q ∈ D, p (A q) = shift q.1 (p q.2)) ∧
        (∀ q ∈ D, (-q.1, A q) ∈ D ∧ A (-q.1, A q) = q.2) ∧
        (∀ a b : ℝ, ∀ k : K,
          (b, k) ∈ D → (a, A (b, k)) ∈ D → (a + b, k) ∈ D →
            A (a, A (b, k)) = A (a + b, k)) := by
  let B : Set (ℝ × K) := ball (0 : ℝ) ε ×ˢ V
  let D : Set (ℝ × K) := B ∩ A ⁻¹' V
  have hB : IsOpen B := isOpen_ball.prod hV
  have hD : IsOpen D := hSmooth.continuousOn.isOpen_inter_preimage hB hV
  have hZero (k : K) (hk : k ∈ V) : (0, k) ∈ D := by
    refine ⟨⟨mem_ball_self hε, hk⟩, ?_⟩
    change A (0, k) ∈ V
    rw [hA₀ k hk]
    exact hk
  have hInverse (q : ℝ × K) (hq : q ∈ D) :
      (-q.1, A q) ∈ D ∧ A (-q.1, A q) = q.2 := by
    have hBase : (-q.1, A q) ∈ B := by
      refine ⟨?_, hq.2⟩
      simpa only [mem_ball_zero_iff, norm_neg] using hq.1.1
    have hEq : A (-q.1, A q) = q.2 := by
      apply hp (hAS _ hBase) (hVS hq.1.2)
      calc
        p (A (-q.1, A q)) = shift (-q.1) (p (A q)) := hPhysical _ hBase
        _ = shift (-q.1) (shift q.1 (p q.2)) :=
          congrArg (shift (-q.1)) (hPhysical q hq.1)
        _ = shift (-q.1 + q.1) (p q.2) := hShiftAdd _ _ _
        _ = p q.2 := by rw [neg_add_cancel, hShift₀]
    refine ⟨⟨hBase, ?_⟩, hEq⟩
    change A (-q.1, A q) ∈ V
    rw [hEq]
    exact hq.1.2
  have hCompose (a b : ℝ) (k : K)
      (hbk : (b, k) ∈ D) (habk : (a, A (b, k)) ∈ D) (hab : (a + b, k) ∈ D) :
      A (a, A (b, k)) = A (a + b, k) := by
    apply hp (hAS _ habk.1) (hAS _ hab.1)
    calc
      p (A (a, A (b, k))) = shift a (p (A (b, k))) := hPhysical _ habk.1
      _ = shift a (shift b (p k)) := congrArg (shift a) (hPhysical _ hbk.1)
      _ = shift (a + b) (p k) := hShiftAdd _ _ _
      _ = p (A (a + b, k)) := (hPhysical _ hab.1).symm
  exact ⟨D, rfl, hD, hZero 0 hV₀, hZero, hA₀, fun _ hq ↦ hq.2,
    hSmooth.mono inter_subset_left, fun q hq ↦ hPhysical q hq.1, hInverse, hCompose⟩

end JainFirst.Analysis
