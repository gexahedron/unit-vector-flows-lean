module

public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockObservation
public import JainFirst.Unconditional.DiscPhysicalNormalization.OriginalClockRank
public import JainFirst.Unconditional.DiscPhysicalNormalization.KernelContinuity

/-!
# Rank and continuous kernels for the selected original normalizations

The two true clock fields are independent at a point of the moving window.
Their compact Gram form is therefore positive definite. The unchanged
measured source contains the two literal compact clock fields, proving
surjectivity of the selected normalization. A finite-dimensional right
inverse then gives local operator-norm-continuous projections onto its
exact kernels in the original source identifications.

This finite-dimensional right inverse is for the two normalization rows.
No inverse of the Floer derivative is assumed or constructed here.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace
open JainFirst.Analysis OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "Pos" => Ioi (0 : ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (hεL : 0 < εL) (hπ : εL < Real.pi)
  (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
  (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ)

/-- Independence is derived from the same original holomorphic disc and
the actual W tube. It is not input to the selected normalization. -/
theorem trineClockCombination_independent (a : Pos) :
    ∃ p : Point, Injective (fun r : ℝ × ℝ ↦
      clockCombination
        (movingCompactDiscClock (discClockCutoff side node) (W.trineFrames x side b) hεL hπ a 0)
        (movingCompactDiscClock (discClockCutoff side node) (W.trineFrames x side b) hεL hπ a 1)
        r p) := by
  let C := discClockCutoff side node
  let R := W.trineFrames x side b
  have hTube := (W.trine x side b node a.val a.property).property.2.2.1
  obtain ⟨p, hp, hRank⟩ := exists_discClockFields_independent_mem_open_core R node a.val
    a.property (W.trineMeasured x side b node a.val a.property).native.tube hTube hεL hπ
    (movingDiscWindow C a) (movingDiscWindow_open C a) (movingDiscWindow_nonempty C a)
    (fun p hp ↦ (movingDiscWindow_core C a hp).1)
    (fun p hp ↦ (movingDiscWindow_core C a hp).2)
  have hCombination (r : ℝ × ℝ) :
      clockCombination (movingCompactDiscClock C R hεL hπ a 0)
        (movingCompactDiscClock C R hεL hπ a 1) r p =
      a.val • (r.1 • discClockField R 0 ((node, a.val), p) +
        r.2 • discClockField R 1 ((node, a.val), p)) := by
    change r.1 • movingDiscClock C R a 0 p + r.2 • movingDiscClock C R a 1 p = _
    rw [movingDiscClock_eq_actual C R a 0 hp, movingDiscClock_eq_actual C R a 1 hp,
      smul_add, smul_comm r.1 a.val, smul_comm r.2 a.val]
  refine ⟨p, fun r s hrs ↦ hRank ?_⟩
  change clockCombination (movingCompactDiscClock C R hεL hπ a 0)
      (movingCompactDiscClock C R hεL hπ a 1) r p =
    clockCombination (movingCompactDiscClock C R hεL hπ a 0)
      (movingCompactDiscClock C R hεL hπ a 1) s p at hrs
  rw [hCombination, hCombination] at hrs
  have h := congrArg (fun v : Fibre ↦ a.val⁻¹ • v) hrs
  simpa only [smul_smul, inv_mul_cancel₀ a.property.ne', one_smul] using h

/-- Both rows of the selected actual normalization are onto on the same
original measured source. Only smooth compact source lifts are used. -/
theorem trineNormalization_surjective (a : Pos) :
    Surjective (trineNormalization W hεL hπ x side b node a) := by
  let C := discClockCutoff side node
  let R := W.trineFrames x side b
  let A := movingCompactDiscClock C R hεL hπ a 0
  let B := movingCompactDiscClock C R hεL hπ a 1
  obtain ⟨u, hu⟩ := exists_measured_compact_field
    (W.trineMeasured x side b node a.val a.property) (movingDiscClock C R a 0)
    (movingDiscClock_smooth C R hεL hπ a 0).contDiffOn
    (movingDiscClock_compact C R a 0) (movingDiscClock_interior C R a 0)
  obtain ⟨v, hv⟩ := exists_measured_compact_field
    (W.trineMeasured x side b node a.val a.property) (movingDiscClock C R a 1)
    (movingDiscClock_smooth C R hεL hπ a 1).contDiffOn
    (movingDiscClock_compact C R a 1) (movingDiscClock_interior C R a 1)
  exact clockObservation_surjective_of_lifts discClockHilbertEmbedding
    discClockHilbertEmbedding_injective A B
    (trineClockCombination_independent W hεL hπ x side b node a)
    (W.trineMeasured x side b node a.val a.property).physicalValue u v hu hv

/-- The retained source-coordinate expression near a positive base
scale uses precisely W's already selected source maps. -/
def trineTransportedNormalization (hδ : 0 ≤ δ) (a₀ : Pos)
    (a : (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood) :
    FaceConformalW1p side node a₀.val δ
      (W.trineMeasured x side b node a₀.val a₀.property).native.chart.planes →L[ℝ] (ℝ × ℝ) :=
  (trineNormalization W hεL hπ x side b node a.val).comp
    (W.trineSourceMap x side b node hεL hπ a₀ hδ a).toContinuousLinearMap

theorem continuous_trineTransportedNormalization (hδ : 0 ≤ δ) (a₀ : Pos) :
    Continuous (trineTransportedNormalization W hεL hπ x side b node hδ a₀) :=
  continuous_trineNormalization W hεL hπ x side b node hδ a₀

/-- A precise, strong local meaning of continuously varying kernels:
operator-norm-continuous projections with exactly the original kernels
as their ranges, fixing every vector in those kernels. -/
def TrineNormalizationKernelsContinuous (hδ : 0 ≤ δ) (a₀ : Pos) : Prop :=
  let α := (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood
  let base : α := ⟨a₀, (W.actualTrineSourceGauge x side b node hεL hπ a₀).base_mem⟩
  let Λ := trineTransportedNormalization W hεL hπ x side b node hδ a₀
  ∃ (U : Set α) (_hU : IsOpen U) (_ha : base ∈ U)
    (P : U →
      FaceConformalW1p side node a₀.val δ
        (W.trineMeasured x side b node a₀.val a₀.property).native.chart.planes →L[ℝ]
      FaceConformalW1p side node a₀.val δ
        (W.trineMeasured x side b node a₀.val a₀.property).native.chart.planes),
    Continuous P ∧ ∀ a : U,
      (P a).range = (Λ a.val).ker ∧ (P a).comp (P a) = P a ∧
      ∀ u ∈ (Λ a.val).ker, P a u = u

/-- The actual selected normalization kernels vary continuously at
every positive base scale, without assuming a PDE inverse or a gauge
for an approaching strip. -/
theorem trineNormalization_kernels_continuous (hδ : 0 ≤ δ) (a₀ : Pos) :
    TrineNormalizationKernelsContinuous W hεL hπ x side b node hδ a₀ := by
  let α := (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood
  let base : α := ⟨a₀, (W.actualTrineSourceGauge x side b node hεL hπ a₀).base_mem⟩
  let Λ := trineTransportedNormalization W hεL hπ x side b node hδ a₀
  have hOnto : Surjective (Λ base) :=
    (trineNormalization_surjective W hεL hπ x side b node a₀).comp
      (W.trineSourceMap x side b node hεL hπ a₀ hδ base).surjective
  obtain ⟨R₀, hR₀⟩ := (Λ base).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hOnto)
  obtain ⟨U, hU, ha, R, proj, _, _, hProj, hSpec⟩ :=
    exists_local_kernelProjection Λ
      (continuous_trineTransportedNormalization W hεL hπ x side b node hδ a₀)
      base R₀ hR₀
  refine ⟨U, hU, ha, proj, hProj, ?_⟩
  intro a
  exact ⟨(hSpec a).2.2.2.1, (hSpec a).2.2.2.2.1, (hSpec a).2.2.2.2.2⟩

end JainFirst.Unconditional.DiscPhysicalNormalization
