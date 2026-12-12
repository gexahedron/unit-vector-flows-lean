module

public import JainFirst.Unconditional.MovingTransitionIntegral.Clocks
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! Common bounded support at finite neck and joint convergence on the two one-way affine families. -/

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

variable {σ₀ σ₁ : ℝ → ℝ} {T : ℕ → ℝ} {t : ℝ}

theorem finite_limit (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (d : Bool) (hn : ∀ m, 0 ≤ T m) (hT : Tendsto T atTop (𝓝 t))
    (v : ℕ → Plane → M) (u : Plane → M)
    (hv : ∀ n, Continuous (v n))
    {C : Set M} (hC : IsCompact C) (hc : ∀ n, MapsTo (v n) closedStrip C)
    {Z : Set Plane} (hZ : Z.Finite)
    (ht : ∀ z ∈ closedStrip, z ∉ Z → Tendsto (fun n ↦ v n z) atTop (𝓝 (u z))) :
    Tendsto (fun m ↦ termAt π σ₀ σ₁ (roundClock d (T m))
      (translatedData Kfirst Ksecond bfirst bsecond (T m) c) (v m)) atTop
      (𝓝 (termAt π σ₀ σ₁ (roundClock d t)
        (translatedData Kfirst Ksecond bfirst bsecond t c) u)) := by
  let F (a : ℝ) := translatedData Kfirst Ksecond bfirst bsecond a c
  obtain ⟨S,hS⟩ := hT.isCompact_insert_range.bddAbove
  have hnon (a) (ha : a ∈ insert t (range T)) : 0 ≤ a := by
    rcases ha with rfl | ⟨m,rfl⟩
    · exact ge_of_tendsto hT (Eventually.of_forall hn)
    · exact hn m
  have hD := Floer.ContinuationData.continuous_family_curvature (J := 𝓘(ℝ)) F
    ((translatedData_fixedDirection_jointSmooth Kfirst Ksecond bfirst bsecond c).of_le (by simp))
  refine term_limit π h₀ h₁ F (roundClock d) hD (continuous_round_derivative d) hT
    (R := S+1) (Hm := endFn A) (Hp := endFn A) (l := side d) (r := side d)
    ?_ ?_ v u hv hC hc hZ ht
  · intro a ha
    have hh := translatedData_cylindricalEnds Kfirst Ksecond bfirst bsecond (hnon a ha) c
    have hle : a ≤ S := hS ha
    exact ⟨fun s hs ↦ hh.1 s (by linarith),fun s hs ↦ hh.2 s (by linarith)⟩
  exact fun a ha ↦ round_ends d (hnon a ha) (by linarith [show a ≤ S from hS ha])

theorem one_way_limit (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (d : Bool) (direction : Λ) (hT : Tendsto T atTop atTop)
    (v : ℕ → Plane → M) (u : Plane → M)
    (hv : ∀ n, Continuous (v n))
    {C : Set M} (hC : IsCompact C) (hc : ∀ n, MapsTo (v n) closedStrip C)
    {Z : Set Plane} (hZ : Z.Finite)
    (ht : ∀ z ∈ closedStrip, z ∉ Z → Tendsto (fun n ↦ v n z) atTop (𝓝 (u z))) :
    Tendsto (fun m ↦ termAt π σ₀ σ₁ (single d)
      (Kfirst.data (shiftedParameter bfirst (T m) direction)) (v m)) atTop
      (𝓝 (termAt π σ₀ σ₁ (single d) (Kfirst.data bfirst) u)) := by
  let F := affineMember Kfirst bfirst direction
  have hD := Floer.ContinuationData.continuous_family_curvature (J := 𝓘(ℝ)) F
    ((affineMember_jointSmooth_hamiltonian Kfirst bfirst direction).of_le (by simp))
  have ha := tendsto_relativeScale_zero.comp hT
  have he : F 0 = Kfirst.data bfirst := by simp [F,affineMember,affineParameter]
  rw [← he]
  exact term_limit π h₀ h₁ F (fun _ ↦ single d) hD
    (((smooth_single d).continuous_deriv le_rfl).comp continuous_snd) ha
    (R := 1) (Hm := endFn A) (Hp := endFn A)
    (fun a _ ↦ Kfirst.cylindricalEnds (affineParameter bfirst direction a))
    (fun _ _ ↦ single_ends d) v u hv hC hc hZ ht


end JainFirst.Unconditional.MovingTransitionIntegral
