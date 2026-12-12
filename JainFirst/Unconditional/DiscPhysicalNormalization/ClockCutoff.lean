module

public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClocks
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockGram
public import JainFirst.Unconditional.DiscPhysicalNormalization.CompactFieldLift
public import JainFirst.Native.NativeDiscFacePreglueClock
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One fixed compact observation window for the original physical clocks

The window is chosen from the original insertion core before choosing a
positive scale. Both clock fields use this same window. It lies strictly
inside the physical strip, so its source lifts satisfy both original
boundary conditions and have compact support. No disc representative,
transport, tube radius, source norm, or target norm is changed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace
open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre

/-- The strict, unchanged physical core of a disc insertion. -/
def discClockCore (side : Bool) (node : ℝ) : Set Point :=
  Floer.openStrip ∩ {p | ‖sideCoordinate side node p‖ < 1 / 8}

theorem isOpen_discClockCore (side : Bool) (node : ℝ) :
    IsOpen (discClockCore side node) :=
  (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (sideCoordinate_contDiff side node).continuous.norm continuous_const)

theorem discClockCore_nonempty (side : Bool) (node : ℝ) :
    (discClockCore side node).Nonempty := by
  let q : ℂ := Complex.I / 16
  have hq : 0 < q.im := by norm_num [q]
  have hcore : ‖(1 : ℂ) * q‖ < 1 / 8 := by norm_num [q, norm_div]
  refine ⟨rescaledPoint side node 1 q,
    rescaledPoint_mem_openStrip_of_clockCore side node zero_lt_one q hq hcore, ?_⟩
  change ‖sideCoordinate side node (rescaledPoint side node 1 q)‖ < 1 / 8
  rw [sideCoordinate_rescaledPoint]
  exact hcore

/-- The one compact window retained for every positive scale. -/
structure DiscClockCutoff (side : Bool) (node : ℝ) where
  point : Point
  bump : ContDiffBump point
  support_core : closedBall point bump.rOut ⊆ discClockCore side node

theorem nonempty_discClockCutoff (side : Bool) (node : ℝ) :
    Nonempty (DiscClockCutoff side node) := by
  obtain ⟨p, hp⟩ := discClockCore_nonempty side node
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.1 (isOpen_discClockCore side node) p hp
  let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  exact ⟨⟨p, β,
    (closedBall_subset_ball (show β.rOut < r from half_lt_self hr)).trans hBall⟩⟩

/-- This choice depends only on the assigned node and its side. -/
def discClockCutoff (side : Bool) (node : ℝ) : DiscClockCutoff side node :=
  (nonempty_discClockCutoff side node).some

namespace DiscClockCutoff

variable {side : Bool} {node : ℝ} (C : DiscClockCutoff side node)

theorem tsupport_core : tsupport (C.bump : Point → ℝ) ⊆ discClockCore side node := by
  rw [C.bump.tsupport_eq]
  exact C.support_core

theorem tsupport_interior : tsupport (C.bump : Point → ℝ) ⊆ Floer.openStrip :=
  fun _ hp ↦ (C.tsupport_core hp).1

theorem innerBall_nonempty : (ball C.point C.bump.rIn).Nonempty :=
  ⟨C.point, mem_ball_self C.bump.rIn_pos⟩

theorem innerBall_core : ball C.point C.bump.rIn ⊆ discClockCore side node :=
  (ball_subset_ball C.bump.rIn_lt_rOut.le).trans (ball_subset_closedBall.trans C.support_core)

theorem one_on_innerBall {p : Point} (hp : p ∈ ball C.point C.bump.rIn) : C.bump p = 1 :=
  C.bump.one_of_mem_closedBall (ball_subset_closedBall hp)

end DiscClockCutoff

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b) {node : ℝ} (C : DiscClockCutoff side node)

/-- The actual native position or scale velocity, localized by the one
fixed physical window. -/
def localizedDiscClock (ε : ℝ) (j : Fin 2) (p : Point) : Fibre :=
  C.bump p • discClockField R j ((node, ε), p)

theorem localizedDiscClock_tsupport (ε : ℝ) (j : Fin 2) :
    tsupport (localizedDiscClock R C ε j) ⊆ tsupport (C.bump : Point → ℝ) :=
  tsupport_smul_subset_left _ _

theorem localizedDiscClock_compact (ε : ℝ) (j : Fin 2) :
    HasCompactSupport (localizedDiscClock R C ε j) := C.bump.hasCompactSupport.smul_right

theorem localizedDiscClock_interior (ε : ℝ) (j : Fin 2) :
    tsupport (localizedDiscClock R C ε j) ⊆ Floer.openStrip :=
  (localizedDiscClock_tsupport R C ε j).trans C.tsupport_interior

theorem localizedDiscClock_smooth (hεL : 0 < εL) (hπ : εL < Real.pi)
    {ε : ℝ} (hε : 0 < ε) (j : Fin 2) :
    ContDiff ℝ ∞ (localizedDiscClock R C ε j) := by
  have hField : ContDiffOn ℝ ∞
      (fun p : Point ↦ discClockField R j ((node, ε), p)) Floer.openStrip :=
    (contDiffOn_discClockField R hεL hπ j).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hp ↦ ⟨⟨mem_univ _, hε⟩, hp⟩)
  exact hField.contDiff_smul_of_tsupport_subset
    (isOpen_Ioo.preimage continuous_snd) C.bump.contDiff.contDiffOn C.tsupport_interior

/-- The complete compact physical clock, in the unchanged native fibre. -/
def compactDiscClock (hεL : 0 < εL) (hπ : εL < Real.pi)
    (ε : ℝ) (hε : 0 < ε) (j : Fin 2) : CompactClockField Fibre where
  field := localizedDiscClock R C ε j
  continuous := (localizedDiscClock_smooth R C hεL hπ hε j).continuous
  compactSupport := localizedDiscClock_compact R C ε j
  interior := localizedDiscClock_interior R C ε j

/-- At every inner observation point the localized field is literally
the actual parameter velocity, without a scalar distortion. -/
theorem localizedDiscClock_eq_actual (ε : ℝ) (j : Fin 2) {p : Point}
    (hp : p ∈ ball C.point C.bump.rIn) :
    localizedDiscClock R C ε j p = discClockField R j ((node, ε), p) := by
  rw [localizedDiscClock, C.one_on_innerBall hp, one_smul]

/-- Joint continuity is proved across the edge of the compact window as
well as on it. In particular it holds at every strictly positive scale. -/
theorem continuous_localizedDiscClock (hεL : 0 < εL) (hπ : εL < Real.pi) (j : Fin 2) :
    Continuous (fun p : {ε : ℝ // 0 < ε} × Point ↦
      localizedDiscClock R C p.1.val j p.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  by_cases hp : p.2 ∈ tsupport (C.bump : Point → ℝ)
  · have hDomain : ((node, p.1.val), p.2) ∈ discClockDomain :=
      ⟨⟨mem_univ _, p.1.property⟩, C.tsupport_interior hp⟩
    have hClock : ContinuousAt (discClockField R j) ((node, p.1.val), p.2) :=
      (contDiffOn_discClockField R hεL hπ j).continuousOn.continuousAt
        (isOpen_discClockDomain.mem_nhds hDomain)
    have hJoint : ContinuousAt
        (fun q : {ε : ℝ // 0 < ε} × Point ↦ discClockField R j ((node, q.1.val), q.2)) p :=
      hClock.comp (x := p) (f := fun q : {ε : ℝ // 0 < ε} × Point ↦ ((node, q.1.val), q.2))
        ((continuousAt_const.prodMk
          (continuous_subtype_val.continuousAt.comp (x := p) continuousAt_fst)).prodMk
          continuousAt_snd)
    exact ((C.bump.contDiff (n := 0)).continuous.comp continuous_snd).continuousAt.smul hJoint
  · have he : ∀ᶠ q : {ε : ℝ // 0 < ε} × Point in 𝓝 p,
        q.2 ∉ tsupport (C.bump : Point → ℝ) :=
      continuousAt_snd.eventually
        ((isClosed_tsupport (C.bump : Point → ℝ)).isOpen_compl.mem_nhds hp)
    apply (show ContinuousAt (fun _ : {ε : ℝ // 0 < ε} × Point ↦ (0 : Fibre)) p from
      continuousAt_const).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    simp only [localizedDiscClock, image_eq_zero_of_notMem_tsupport hq, zero_smul]

/-- A fixed positive pairing for the native product fibre. Its norm is
used only to define moments; the original source norm is retained. -/
def discClockHilbertEmbedding : Fibre →L[ℝ]
    PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.comp
    trineSpatialFibreEquiv.toContinuousLinearMap

theorem discClockHilbertEmbedding_injective : Injective discClockHilbertEmbedding :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))).symm.injective).comp
    trineSpatialFibreEquiv.injective

end JainFirst.Unconditional.DiscPhysicalNormalization
