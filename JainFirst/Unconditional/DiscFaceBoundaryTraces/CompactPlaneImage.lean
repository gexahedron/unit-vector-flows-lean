module

public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryRecovery
public import TauCeti.Topology.UniformlyLocallyConnected
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-!
# Uniform reverse traces from the actual compact plane image

The radius below is chosen from the brane and the common fibre bounds,
before the map and its trace plane.  The closed plane ball has compact
image.  In a sufficiently small connected brane neighbourhood its image
is also open: the inverse bound prevents the representing vector from
lying on the sphere boundary.  This supplies actual inverse coordinates,
without choosing another tube or assuming a reverse trace statement.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.DiscFaceBoundaryTraces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M]

/-- A single ambient radius works for every fibre with the same inverse
bound and the same original brane.  The returned preimage is in the open
plane ball, even though compactness is applied to its closed ball. -/
theorem exists_uniform_plane_image_radius
    (S : Set M) (hS : IsUniformlyLocallyConnected S)
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ∃ η > (0 : ℝ), ∀ (f : E → M) (Q : Submodule ℝ E),
      ContinuousOn f (closedBall (0 : E) a) →
      (∀ v ∈ closedBall (0 : E) a, ‖v‖ ≤ L * dist (f v) (f 0)) →
      (∀ v ∈ (Q : Set E) ∩ ball 0 a,
        f '' ((Q : Set E) ∩ ball 0 a) ∈ 𝓝[S] (f v)) →
      f 0 ∈ S → ∀ y ∈ S, dist y (f 0) < η →
        y ∈ f '' ((Q : Set E) ∩ ball 0 a) := by
  have hL1 : 0 < L + 1 := by linarith
  obtain ⟨η, hη, hJoin⟩ := hS.exists_isConnected (div_pos (half_pos ha) hL1)
  refine ⟨η, hη, fun f Q hf hLower hLocal hp y hy hNear ↦ ?_⟩
  obtain ⟨C, hCS, hC, hpC, hyC, hSmall⟩ :=
    hJoin (f 0) hp y hy (by simpa only [dist_comm] using hNear)
  have hStrict (v : E) (hv : v ∈ closedBall 0 a) (hfC : f v ∈ C) :
      v ∈ ball (0 : E) a := by
    have hd := hSmall (f v) hfC (f 0) hpC
    have hd' := (le_div_iff₀ hL1).mp hd
    have hLow := hLower v hv
    have hNonneg : 0 ≤ dist (f v) (f 0) := dist_nonneg
    rw [mem_ball_zero_iff]
    nlinarith
  let K : Set E := (Q : Set E) ∩ closedBall 0 a
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E) a).inter_left Q.isClosed_of_finiteDimensional
  have hImage : IsClosed (f '' K) :=
    (hK.image_of_continuousOn (hf.mono inter_subset_right)).isClosed
  let A : Set C := {z | z.val ∈ f '' K}
  have hClosed : IsClosed A := hImage.preimage continuous_subtype_val
  have hOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨v, hv, hfv⟩ := hz
    have hv' : v ∈ ball (0 : E) a := hStrict v hv.2 (hfv.symm ▸ z.property)
    have h := hLocal v ⟨hv.1, hv'⟩
    rw [hfv] at h
    have hzS : Tendsto (Subtype.val : C → M) (𝓝 z) (𝓝[S] z.val) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun w : C ↦ hCS w.property⟩
    filter_upwards [hzS.eventually_mem h] with w hw
    obtain ⟨v', hv', hv'w⟩ := hw
    exact ⟨v', ⟨hv'.1, ball_subset_closedBall hv'.2⟩, hv'w⟩
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC
  have hpA : (⟨f 0, hpC⟩ : C) ∈ A :=
    ⟨0, ⟨Q.zero_mem, mem_closedBall_self ha.le⟩, rfl⟩
  have hAll : A = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨_, hpA⟩
  have hyA : (⟨y, hyC⟩ : C) ∈ A := hAll.symm ▸ mem_univ _
  obtain ⟨v, hv, hfv⟩ := hyA
  exact ⟨v, ⟨hv.1, hStrict v hv.2 (hfv.symm ▸ hyC)⟩, hfv⟩

/-- Common forward and inverse bounds turn the preceding ambient
neighbourhood into a common coefficient ball with an exact trace iff.
The ambient existence clause is retained for inverse-coordinate users. -/
theorem exists_uniform_fibre_trace_radii
    (S : Set M) (hS : IsUniformlyLocallyConnected S)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    ∃ η > (0 : ℝ), ∃ r > (0 : ℝ), r < R ∧
      ∀ (f : E → M) (Q : Submodule ℝ E),
        ContinuousOn f (closedBall (0 : E) (R / 2)) →
        (∀ v ∈ ball (0 : E) R, ‖v‖ ≤ L * dist (f v) (f 0)) →
        (∀ v ∈ (Q : Set E) ∩ ball 0 (R / 2),
          f '' ((Q : Set E) ∩ ball 0 (R / 2)) ∈ 𝓝[S] (f v)) →
        f 0 ∈ S → InjOn f (ball 0 R) →
        (∀ v ∈ ball (0 : E) R, dist (f v) (f 0) ≤ L * ‖v‖) →
        (∀ v ∈ Q, v ∈ ball (0 : E) R → f v ∈ S) →
        (∀ y ∈ S, dist y (f 0) < η →
          ∃ v ∈ (Q : Set E) ∩ ball 0 (R / 2), f v = y) ∧
        (∀ v ∈ ball (0 : E) r, f v ∈ S ↔ v ∈ Q) := by
  obtain ⟨η, hη, hImage⟩ :=
    exists_uniform_plane_image_radius (E := E) S hS (half_pos hR) hL
  let r := min (R / 2) (η / (L + 1))
  have hL1 : 0 < L + 1 := by linarith
  have hr : 0 < r := lt_min (half_pos hR) (div_pos hη hL1)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  refine ⟨η, hη, r, hr, hrR, fun f Q hf hLower hLocal hp hInj hUpper hForward ↦ ?_⟩
  have hHalf : closedBall (0 : E) (R / 2) ⊆ ball 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  have hCover := hImage f Q hf (fun v hv ↦ hLower v (hHalf hv)) hLocal hp
  refine ⟨fun y hy hNear ↦ hCover y hy hNear, fun v hv ↦ ?_⟩
  have hvR : v ∈ ball (0 : E) R := ball_subset_ball hrR.le hv
  constructor
  · intro hy
    have hnorm : ‖v‖ < η / (L + 1) :=
      (mem_ball_zero_iff.mp hv).trans_le (min_le_right _ _)
    have hnorm' := (lt_div_iff₀ hL1).mp hnorm
    have hUp := hUpper v hvR
    have hNear : dist (f v) (f 0) < η := by
      nlinarith [norm_nonneg v]
    obtain ⟨w, hw, hwv⟩ := hCover (f v) hy hNear
    have hwR : w ∈ ball (0 : E) R :=
      ball_subset_ball (half_lt_self hR).le hw.2
    have he : w = v := hInj hwR hvR hwv
    exact he ▸ hw.1
  · exact fun hq ↦ hForward v hq hvR

end JainFirst.Unconditional.DiscFaceBoundaryTraces
