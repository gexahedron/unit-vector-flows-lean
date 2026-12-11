module

public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockCutoff
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockContinuity

/-!
# A physical window that follows the shrinking original disc

The reference window is dilated about the original attaching node by
`ε / (1 + ε)`. Thus it is asymptotic to the disc's physical scale at zero,
stays in the original insertion core at every positive scale, and varies
continuously without any change of the marked representative or tube.

Only the observation window moves. The two velocities are still the
derivatives of the same original physical preglue at a fixed physical
observation point, as established in `ActualClocks`.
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
set_option maxHeartbeats 1800000

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "Pos" => Ioi (0 : ℝ)

/-- Positive observation width, asymptotic to the actual disc scale. -/
def discClockWindowScale (a : Pos) : ℝ := a.val / (1 + a.val)

theorem discClockWindowScale_pos (a : Pos) : 0 < discClockWindowScale a :=
  div_pos a.property (add_pos zero_lt_one a.property)

theorem discClockWindowScale_le_one (a : Pos) : discClockWindowScale a ≤ 1 :=
  (div_le_one (add_pos zero_lt_one a.property)).2 (by linarith)

theorem continuous_discClockWindowScale : Continuous discClockWindowScale :=
  continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
    (fun a ↦ ne_of_gt (add_pos zero_lt_one a.property))

/-- Physical dilation about the actual attaching point on its original
boundary edge. It is defined on the whole physical plane. -/
def discClockDilation (side : Bool) (node r : ℝ) (hr : 0 < r) : Point ≃ₜ Point where
  toFun p := (node, if side then 1 else 0) + r • (p - (node, if side then 1 else 0))
  invFun p := (node, if side then 1 else 0) + r⁻¹ • (p - (node, if side then 1 else 0))
  left_inv p := by
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
      add_sub_cancel]
  right_inv p := by
    simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem sideCoordinate_discClockDilation (side : Bool) (node r : ℝ) (hr : 0 < r)
    (p : Point) :
    sideCoordinate side node (discClockDilation side node r hr p) =
      (r : ℂ) * sideCoordinate side node p := by
  apply Complex.ext <;> cases side <;>
    simp [discClockDilation, sideCoordinate, Complex.mul_re, Complex.mul_im] <;> ring

theorem discClockDilation_mem_core (side : Bool) (node r : ℝ) (hr : 0 < r)
    (hr₁ : r ≤ 1) {p : Point} (hp : p ∈ discClockCore side node) :
    discClockDilation side node r hr p ∈ discClockCore side node := by
  refine ⟨?_, ?_⟩
  · have hlo := hp.1.1
    have hhi := hp.1.2
    cases side
    · simpa [discClockDilation] using
        (show 0 < r * p.2 ∧ r * p.2 < 1 from
          ⟨mul_pos hr hlo, (mul_lt_mul_of_pos_left hhi hr).trans_le (by simpa using hr₁)⟩)
    · change 0 < 1 + r * (p.2 - 1) ∧ 1 + r * (p.2 - 1) < 1
      have hlt : r * (1 - p.2) < 1 :=
        (mul_lt_mul_of_pos_left (show 1 - p.2 < 1 by linarith) hr).trans_le
          (by simpa using hr₁)
      have hpos := mul_pos hr (show 0 < 1 - p.2 by linarith)
      constructor <;> nlinarith
  · change ‖sideCoordinate side node (discClockDilation side node r hr p)‖ < 1 / 8
    rw [sideCoordinate_discClockDilation, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr₁).trans_lt hp.2

/-- One common compact set contains every positive-scale observation
window. This set is only an integration aid; the actual support stays
strictly inside the original open strip. -/
def discClockWindowBound (node : ℝ) : Set Point :=
  Icc (node - 1) (node + 1) ×ˢ Icc (0 : ℝ) 1

theorem discClockWindowBound_compact (node : ℝ) : IsCompact (discClockWindowBound node) :=
  isCompact_Icc.prod isCompact_Icc

theorem discClockCore_subset_windowBound (side : Bool) (node : ℝ) :
    discClockCore side node ⊆ discClockWindowBound node := by
  intro p hp
  have hr := Complex.abs_re_le_norm (sideCoordinate side node p)
  have hx : |p.1 - node| < 1 := by
    have h := hr.trans_lt hp.2
    cases side
    · simp [sideCoordinate_re] at h
      linarith
    · simp [sideCoordinate_re] at h
      rw [abs_sub_comm node p.1] at h
      linarith
  refine ⟨?_, hp.1.1.le, hp.1.2.le⟩
  have hh := abs_lt.mp hx
  constructor <;> linarith

variable {side : Bool} {node : ℝ} (C : DiscClockCutoff side node)

/-- The retained reference bump pulled to the actual shrinking window. -/
def movingDiscCutoff (a : Pos) (p : Point) : ℝ :=
  C.bump ((discClockDilation side node (discClockWindowScale a)
    (discClockWindowScale_pos a)).symm p)

theorem movingDiscCutoff_smooth (a : Pos) : ContDiff ℝ ∞ (movingDiscCutoff C a) := by
  apply C.bump.contDiff.comp
  change ContDiff ℝ ∞ (fun p : Point ↦
    (node, if side then 1 else 0) + (discClockWindowScale a)⁻¹ •
      (p - (node, if side then 1 else 0)))
  fun_prop

theorem movingDiscCutoff_compact (a : Pos) : HasCompactSupport (movingDiscCutoff C a) :=
  C.bump.hasCompactSupport.comp_homeomorph
    (discClockDilation side node (discClockWindowScale a) (discClockWindowScale_pos a)).symm

theorem movingDiscCutoff_core (a : Pos) :
    tsupport (movingDiscCutoff C a) ⊆ discClockCore side node := by
  intro p hp
  let D := discClockDilation side node (discClockWindowScale a) (discClockWindowScale_pos a)
  have h : D.symm p ∈ tsupport (C.bump : Point → ℝ) :=
    tsupport_comp_subset_preimage (C.bump : Point → ℝ) D.symm.continuous hp
  have hh := discClockDilation_mem_core side node (discClockWindowScale a)
    (discClockWindowScale_pos a) (discClockWindowScale_le_one a) (C.tsupport_core h)
  change D (D.symm p) ∈ discClockCore side node at hh
  rw [D.apply_symm_apply] at hh
  exact hh

theorem movingDiscCutoff_interior (a : Pos) :
    tsupport (movingDiscCutoff C a) ⊆ openStrip := fun _ hp ↦ (movingDiscCutoff_core C a hp).1

/-- The nonempty open plateau, transported by the same physical dilation. -/
def movingDiscWindow (a : Pos) : Set Point :=
  (discClockDilation side node (discClockWindowScale a) (discClockWindowScale_pos a)).symm ⁻¹'
    ball C.point C.bump.rIn

theorem movingDiscWindow_open (a : Pos) : IsOpen (movingDiscWindow C a) :=
  isOpen_ball.preimage
    (discClockDilation side node (discClockWindowScale a) (discClockWindowScale_pos a)).symm.continuous

theorem movingDiscWindow_nonempty (a : Pos) : (movingDiscWindow C a).Nonempty := by
  refine ⟨discClockDilation side node (discClockWindowScale a) (discClockWindowScale_pos a) C.point, ?_⟩
  change _ ∈ ball C.point C.bump.rIn
  rw [Homeomorph.symm_apply_apply]
  exact mem_ball_self C.bump.rIn_pos

theorem movingDiscWindow_core (a : Pos) : movingDiscWindow C a ⊆ discClockCore side node := by
  intro p hp
  have h := discClockDilation_mem_core side node (discClockWindowScale a)
    (discClockWindowScale_pos a) (discClockWindowScale_le_one a) (C.innerBall_core hp)
  simpa only [Homeomorph.apply_symm_apply] using h

theorem movingDiscCutoff_one (a : Pos) {p : Point} (hp : p ∈ movingDiscWindow C a) :
    movingDiscCutoff C a p = 1 := C.one_on_innerBall hp

theorem continuous_discClockWindowInverse :
    Continuous (fun p : Pos × Point ↦
      (discClockDilation side node (discClockWindowScale p.1)
        (discClockWindowScale_pos p.1)).symm p.2) := by
  change Continuous (fun p : Pos × Point ↦
    (node, if side then 1 else 0) + (discClockWindowScale p.1)⁻¹ •
      (p.2 - (node, if side then 1 else 0)))
  exact continuous_const.add
    (((continuous_discClockWindowScale.comp continuous_fst).inv₀
      (fun p ↦ (discClockWindowScale_pos p.1).ne')).smul
        (continuous_snd.sub continuous_const))

theorem continuous_movingDiscCutoff :
    Continuous (fun p : Pos × Point ↦ movingDiscCutoff C p.1 p.2) :=
  (C.bump.contDiff (n := 0)).continuous.comp continuous_discClockWindowInverse

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b)

/-- The actual dimensionless node and logarithmic-scale clock field in
the scale-following physical window. Both literal parameter derivatives
are multiplied by the same positive scale. -/
def movingDiscClock (a : Pos) (j : Fin 2) (p : Point) : Fibre :=
  movingDiscCutoff C a p • (a.val • discClockField R j ((node, a.val), p))

theorem movingDiscClock_tsupport (a : Pos) (j : Fin 2) :
    tsupport (movingDiscClock C R a j) ⊆ tsupport (movingDiscCutoff C a) :=
  tsupport_smul_subset_left _ _

theorem movingDiscClock_compact (a : Pos) (j : Fin 2) :
    HasCompactSupport (movingDiscClock C R a j) := (movingDiscCutoff_compact C a).smul_right

theorem movingDiscClock_interior (a : Pos) (j : Fin 2) :
    tsupport (movingDiscClock C R a j) ⊆ openStrip :=
  (movingDiscClock_tsupport C R a j).trans (movingDiscCutoff_interior C a)

theorem movingDiscClock_uniformSupport (a : Pos) (j : Fin 2) :
    tsupport (movingDiscClock C R a j) ⊆ discClockWindowBound node :=
  (movingDiscClock_tsupport C R a j).trans
    ((movingDiscCutoff_core C a).trans (discClockCore_subset_windowBound side node))

theorem movingDiscClock_smooth (hεL : 0 < εL) (hπ : εL < Real.pi) (a : Pos) (j : Fin 2) :
    ContDiff ℝ ∞ (movingDiscClock C R a j) := by
  have hEmbed : ContDiffOn ℝ ∞
      (fun p : Point ↦ ((node, a.val), p)) openStrip :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hClock : ContDiffOn ℝ ∞
      (fun p : Point ↦ discClockField R j ((node, a.val), p)) openStrip :=
    (contDiffOn_discClockField R hεL hπ j).comp hEmbed
      (fun _ hp ↦ ⟨⟨mem_univ node, a.property⟩, hp⟩)
  have hScalar : ContDiffOn ℝ ∞ (fun _ : Point ↦ a.val) openStrip :=
    contDiffOn_const
  have hField : ContDiffOn ℝ ∞
      (fun p : Point ↦ a.val • discClockField R j ((node, a.val), p)) openStrip := by
    simpa only [Pi.smul_def'] using hScalar.smul hClock
  exact hField.contDiff_smul_of_tsupport_subset
    (isOpen_Ioo.preimage continuous_snd) (movingDiscCutoff_smooth C a).contDiffOn
      (movingDiscCutoff_interior C a)

def movingCompactDiscClock (hεL : 0 < εL) (hπ : εL < Real.pi)
    (a : Pos) (j : Fin 2) : CompactClockField Fibre where
  field := movingDiscClock C R a j
  continuous := (movingDiscClock_smooth C R hεL hπ a j).continuous
  compactSupport := movingDiscClock_compact C R a j
  interior := movingDiscClock_interior C R a j

theorem movingDiscClock_eq_actual (a : Pos) (j : Fin 2) {p : Point}
    (hp : p ∈ movingDiscWindow C a) :
    movingDiscClock C R a j p = a.val • discClockField R j ((node, a.val), p) := by
  rw [movingDiscClock, movingDiscCutoff_one C a hp, one_smul]

theorem continuous_movingDiscClock (hεL : 0 < εL) (hπ : εL < Real.pi) (j : Fin 2) :
    Continuous (fun p : Pos × Point ↦ movingDiscClock C R p.1 j p.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  let D := discClockDilation side node (discClockWindowScale p.1) (discClockWindowScale_pos p.1)
  by_cases hp : D.symm p.2 ∈ tsupport (C.bump : Point → ℝ)
  · have hpCore := discClockDilation_mem_core side node (discClockWindowScale p.1)
      (discClockWindowScale_pos p.1) (discClockWindowScale_le_one p.1) (C.tsupport_core hp)
    change D (D.symm p.2) ∈ discClockCore side node at hpCore
    rw [D.apply_symm_apply] at hpCore
    have hpStrip : p.2 ∈ openStrip := hpCore.1
    have hDomain : ((node, p.1.val), p.2) ∈ discClockDomain :=
      ⟨⟨mem_univ _, p.1.property⟩, hpStrip⟩
    have hClock : ContinuousAt (discClockField R j) ((node, p.1.val), p.2) :=
      (contDiffOn_discClockField R hεL hπ j).continuousOn.continuousAt
        (isOpen_discClockDomain.mem_nhds hDomain)
    have hJoint : ContinuousAt
        (fun q : Pos × Point ↦ discClockField R j ((node, q.1.val), q.2)) p :=
      hClock.comp (x := p) (f := fun q : Pos × Point ↦ ((node, q.1.val), q.2))
        ((continuousAt_const.prodMk
          (continuous_subtype_val.continuousAt.comp (x := p) continuousAt_fst)).prodMk
          continuousAt_snd)
    exact (continuous_movingDiscCutoff C).continuousAt.smul
      ((continuous_subtype_val.comp continuous_fst).continuousAt.smul hJoint)
  · have he : ∀ᶠ q : Pos × Point in 𝓝 p,
        (discClockDilation side node (discClockWindowScale q.1)
          (discClockWindowScale_pos q.1)).symm q.2 ∉ tsupport (C.bump : Point → ℝ) :=
      (continuous_discClockWindowInverse (side := side) (node := node)).continuousAt.eventually
        ((isClosed_tsupport (C.bump : Point → ℝ)).isOpen_compl.mem_nhds hp)
    apply (show ContinuousAt (fun _ : Pos × Point ↦ (0 : Fibre)) p from
      continuousAt_const).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    simp only [movingDiscClock, movingDiscCutoff, image_eq_zero_of_notMem_tsupport hq, zero_smul]

end JainFirst.Unconditional.DiscPhysicalNormalization
