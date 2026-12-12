module

public import JainFirst.Pairwise.UpperHamiltonianData
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Tactic.Linarith

/-! # The complete transformed Hamiltonian paths -/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4.UpperTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hω : form.IsSymplectic)

local notation "nd" => hω.isNondegenerate
local notation "B" => upperFrameData A P hω


theorem upper_velocity_forward (x : M) (t : ℝ) :
    (chordVectorField B t (chordFlow A 0 t x) : E) =
      (mfderiv I I (chordFlow A 0 t) x (chordVectorField P t x) : E) +
      chordVectorField A t (chordFlow A 0 t x) := by
  let y := chordFlow A 0 t x
  let e := upperInverseTangent A nd y t
  have he := e.symm_apply_eq.mpr (upper_velocity A P hω y t).symm
  have h : (mfderiv I I (chordFlow A 0 t) (chordFlow A t 0 y)
      (chordVectorField P t (chordFlow A t 0 y)) : E) =
        (chordVectorField B t y : E) - (chordVectorField A t y : E) :=
    (upperInverseTangent_symm_apply A nd y t _).symm.trans he
  have hy : chordFlow A t 0 y = x := by
    unfold y
    rw [chordFlow_trans A nd, chordFlow_self]
  rw [hy] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

/-- The maps of the two flows compose on every time slice, including
the two original endpoints. -/
theorem upper_flow (x : M) (t : ℝ) :
    chordFlow B 0 t x = chordFlow A 0 t (chordFlow P 0 t x) := by
  let γ (s : ℝ) := chordFlow A 0 s (chordFlow P 0 s x)
  have he (u : ℝ) : HasMFDerivAt 𝓘(ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField B u (γ u))) := by
    have hu : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s) u (1 : ℝ →L[ℝ] ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_id _)
    have h := hasMFDerivAt_timeDependentFlowOf_comp
      (chordVectorField_complete A nd) ((chordVectorField_smooth A nd).of_le (by simp))
      hu (chordFlow_hasMFDerivAt P nd 0 u x) 0
    refine h.congr_mfderiv ?_
    symm
    apply ContinuousLinearMap.ext
    intro r
    change (r • (chordVectorField B u (γ u) : E)) =
      (mfderiv I I (chordFlow A 0 u) (chordFlow P 0 u x)
        (r • chordVectorField P u (chordFlow P 0 u x)) : E) +
      r • (chordVectorField A u (γ u) : E)
    unfold γ
    rw [upper_velocity_forward, smul_add, map_smul]
  have h₀ : (0 : ℝ) ∈ Ioo (min 0 t - 1) (max 0 t + 1) :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  have ht : t ∈ Ioo (min 0 t - 1) (max 0 t + 1) :=
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  have hh : chordFlow B 0 t (γ 0) = γ t :=
    timeDependentFlowOf_eq_of_hasMFDerivAt
      ((chordVectorField_smooth B nd).of_le (by simp)) (fun s _ ↦ he s) h₀ ht
  simpa only [γ, chordFlow_self] using hh

variable {L₀ L₁ : Set M}

local notation "U" => chordFlow A 0 1 '' L₁

/-- Keeping the lower support fixed identifies the entire initial-point locus. -/
theorem upper_initial (L₀ L₁ : Set M) :
    chordInitialPoints B L₀ (chordFlow A 0 1 '' L₁) = chordInitialPoints P L₀ L₁ := by
  have hi : Injective (chordFlow A 0 1) := by
    apply LeftInverse.injective (g := chordFlow A 1 0)
    intro x
    rw [chordFlow_trans A nd, chordFlow_self]
  ext x
  change (x ∈ L₀ ∧ chordFlow B 0 1 x ∈ chordFlow A 0 1 '' L₁) ↔
    (x ∈ L₀ ∧ chordFlow P 0 1 x ∈ L₁)
  rw [upper_flow, hi.mem_set_image]

def upperChordEquiv :
    HamiltonianChord P L₀ L₁ ≃ HamiltonianChord B L₀ U :=
  (chordInitialEquiv P nd).trans
    ((Equiv.subtypeEquiv (Equiv.refl M) (p := fun x ↦ x ∈ chordInitialPoints P L₀ L₁)
      (q := fun x ↦ x ∈ chordInitialPoints B L₀ U) (fun x ↦ by rw [upper_initial]; rfl)).trans
      (chordInitialEquiv B nd).symm)

/-- The identification transports every point of the path. -/
theorem upperChordEquiv_apply (x : HamiltonianChord P L₀ L₁) (t : ChordInterval) :
    (upperChordEquiv A P hω x).val t = chordFlow A 0 t.val (x.val t) := by
  have hx : (upperChordEquiv A P hω x).val chordStart = x.val chordStart := by
    change ((chordInitialEquiv B nd) (upperChordEquiv A P hω x)).val = _
    rw [upperChordEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [← chord_eq_flow B nd (upperChordEquiv A P hω x) t, hx, upper_flow,
    chord_eq_flow P nd x t]

end JainFirst.Floer.V4.UpperTransport
