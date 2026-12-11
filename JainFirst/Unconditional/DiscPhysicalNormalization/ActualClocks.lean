module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceActualPositiveScaleTube
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentification
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# The two actual physical disc clocks

The node and scale are differentiated in the same original preglue.
Its physical ambient derivative is then read by the Gram inverse of the
true native tube differential at zero.  The fixed reference preglue below
only spells out the common finite formula: all original centres have
exactly the same retained midpoint.  The original rotation field and all
its node/scale-dependent tubes are retained.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Analysis Floer Floer.V4 _root_.JainFirst.Pairwise
  _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ClockPoint" => ((ℝ × ℝ) × Point)
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Fibre" => TrineArcFibre
local notation "Square" => (ChordInterval × ChordInterval)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "mid" => (stripTransportMidpoint, stripTransportMidpoint)

/-- Node, positive scale, and an interior physical strip point. -/
def discClockDomain : Set ClockPoint :=
  ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ Floer.openStrip

theorem isOpen_discClockDomain : IsOpen discClockDomain :=
  (isOpen_univ.prod isOpen_Ioi).prod (isOpen_Ioo.preimage continuous_snd)

/-- The first coordinate changes the original attaching node; the second
changes its positive gluing scale. The physical observation point is fixed. -/
def discClockDirection (j : Fin 2) : ClockPoint :=
  if j = 0 then ((1, 0), (0, 0)) else ((0, 1), (0, 0))

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}

/-- A fixed expression of the original shared-midpoint ambient formula. -/
def discClockReference (b : RetainedOriginalTrineFaceFibre F aL x side) :
    C(Square, TrineProduct) := TrineFace.preglue b 0 (show (0 : ℝ) < 1 from zero_lt_one)

/-- The finite formula is identical at every node and positive scale,
because the original physical midpoint is identical. -/
theorem discClockFormula_eq_actual
    (b : RetainedOriginalTrineFaceFibre F aL x side)
    (hεL : 0 < εL) (hπ : εL < Real.pi) (node ε : ℝ) (hε : 0 < ε) :
    trineSpatialResidualAmbient (discClockReference b) =
      trineSpatialResidualAmbient (TrineFace.preglue b node hε) := by
  have hm : discClockReference b mid = TrineFace.preglue b node hε mid :=
    (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b 0
      (show (0 : ℝ) < 1 from zero_lt_one)).trans
      (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε).symm
  funext p
  unfold trineSpatialResidualAmbient
  exact congrFun (trineSpatialAmbientFeature_eq_of_midpoint (discClockReference b)
    (TrineFace.preglue b node hε) hm) (p.1, trineSpatialFibreEquiv p.2)

variable (R : RetainedTrineDiscActualTransport b)

/-- The actual retained finite features with both physical parameters
free. Translation in the node is exactly translation in the strip input. -/
def discClockFeatures (p : ClockPoint) : TrineSpatialFeatures :=
  jointPositiveScaleTrineFeatures R 0 (p.1.2, (p.2.1 - p.1.1, p.2.2))

theorem discClockFeatures_eq_joint (node ε : ℝ) (p : Point) :
    discClockFeatures R ((node, ε), p) = jointPositiveScaleTrineFeatures R node (ε, p) := by
  simp only [discClockFeatures, jointPositiveScaleTrineFeatures, discCoordinate,
    sideCoordinate, sub_zero]

theorem contDiffOn_discClockFeatures :
    ContDiffOn ℝ ∞ (discClockFeatures R) discClockDomain := by
  let k (p : ClockPoint) : ℝ × Point := (p.1.2, (p.2.1 - p.1.1, p.2.2))
  have hk : ContDiff ℝ ∞ k := by fun_prop
  exact (contDiffOn_jointPositiveScaleTrineFeatures R 0).comp hk.contDiffOn
    (fun p hp ↦ ⟨hp.1.2, Ioo_subset_Icc_self hp.2⟩)

theorem discClockFeatures_eq_actual
    (hεL : 0 < εL) (hπ : εL < Real.pi) (node ε : ℝ) (hε : 0 < ε)
    (p : Point) (hp : p ∈ Floer.closedStrip) :
    discClockFeatures R ((node, ε), p) =
      trineSpatialResidualFeatureMap (TrineFace.preglue b node hε)
        (R.transport node ε hε) p := by
  rw [discClockFeatures_eq_joint]
  exact jointPositiveScaleTrineFeatures_eq_actual R node hεL hπ ε hε p hp

/-- The physical ambient centre of the actual node/scale-dependent
preglue, before passing to any Sobolev coordinates. -/
def discClockAmbientCentre (p : ClockPoint) : Ambient :=
  trineSpatialResidualAmbient (discClockReference b) (discClockFeatures R p, 0)

theorem contDiffOn_discClockAmbientCentre :
    ContDiffOn ℝ ∞ (discClockAmbientCentre R) discClockDomain :=
  (contDiff_trineSpatialResidualAmbient (discClockReference b)).comp_contDiffOn
    ((contDiffOn_discClockFeatures R).prodMk contDiffOn_const)

/-- Exact readback of the original physical map at every node and every
positive scale. In particular these clocks do not differentiate a model
disc or a substituted local chart. -/
theorem discClockAmbientCentre_eq_actual
    (hεL : 0 < εL) (hπ : εL < Real.pi) (node ε : ℝ) (hε : 0 < ε)
    (p : Point) (hp : p ∈ Floer.closedStrip) :
    discClockAmbientCentre R ((node, ε), p) =
      trineSpatialInclusion (stripMap (TrineFace.preglue b node hε) p) := by
  unfold discClockAmbientCentre
  rw [discClockFormula_eq_actual b hεL hπ node ε hε,
    discClockFeatures_eq_actual R hεL hπ node ε hε p hp]
  change trineSpatialResidualAmbient (TrineFace.preglue b node hε)
    (trineSpatialFeatures (TrineFace.preglue b node hε) (R.transport node ε hε)
      (stripParameter p.1, chordParameter p.2), 0) = _
  rw [trineSpatialResidualAmbient_eq_compactTube, trineSpatialCompactTube_zero]
  rfl

/-- The true native Gram reader is available at every original centre;
its domain is proved from the original tube, not supplied as clock data. -/
theorem discClockFeatures_mem_residualDomain
    (hεL : 0 < εL) (hπ : εL < Real.pi) {p : ClockPoint}
    (hp : p ∈ discClockDomain) :
    (discClockFeatures R p, (0 : Fibre)) ∈
      trineSpatialResidualDomain (discClockReference b) := by
  let f := TrineFace.preglue b p.1.1 hp.1.2
  let T := R.transport p.1.1 p.1.2 hp.1.2
  let q : Square := (stripParameter p.2.1, chordParameter p.2.2)
  have hFeatures : discClockFeatures R p = trineSpatialFeatures f T q :=
    discClockFeatures_eq_actual R hεL hπ p.1.1 p.1.2 hp.1.2 p.2
      (Ioo_subset_Icc_self hp.2)
  unfold trineSpatialResidualDomain
  rw [discClockFormula_eq_actual b hεL hπ p.1.1 p.1.2 hp.1.2, hFeatures]
  refine ⟨trineSpatialResidualVertical_injective_center f T q, ?_⟩
  rw [trineSpatialResidualAmbient_eq_compactTube, trineSpatialCompactTube_zero]
  exact trineSpatialInclusion_mem_ambientOpen _

/-- The inverse of the actual original native vertical differential. -/
def discClockRead (p : ClockPoint) : Ambient →L[ℝ] Fibre :=
  trineSpatialResidualRead (discClockReference b) (discClockFeatures R p, 0)

theorem contDiffOn_discClockRead (hεL : 0 < εL) (hπ : εL < Real.pi) :
    ContDiffOn ℝ ∞ (discClockRead R) discClockDomain :=
  (contDiffOn_trineSpatialResidualRead (discClockReference b)).comp
    ((contDiffOn_discClockFeatures R).prodMk contDiffOn_const)
    (fun _ hp ↦ discClockFeatures_mem_residualDomain R hεL hπ hp)

theorem discClockRead_leftInverse (hεL : 0 < εL) (hπ : εL < Real.pi)
    {p : ClockPoint} (hp : p ∈ discClockDomain) (v : Fibre) :
    discClockRead R p
      (fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
        (discClockFeatures R p, 0) v) = v :=
  trineSpatialResidualRead_apply _ _ (discClockFeatures_mem_residualDomain R hεL hπ hp) v

/-- The actual node and scale velocities, read in the original native
fibre by the true inverse differential. -/
def discClockField (j : Fin 2) (p : ClockPoint) : Fibre :=
  discClockRead R p (fderiv ℝ (discClockAmbientCentre R) p (discClockDirection j))

theorem contDiffOn_discClockField (hεL : 0 < εL) (hπ : εL < Real.pi) (j : Fin 2) :
    ContDiffOn ℝ ∞ (discClockField R j) discClockDomain :=
  (contDiffOn_discClockRead R hεL hπ).clm_apply
    (((contDiffOn_discClockAmbientCentre R).fderiv_of_isOpen isOpen_discClockDomain
      (by simp)).clm_apply contDiffOn_const)

/-- The parameter derivative is the ordinary derivative of the same
physical ambient centre with its observation point held fixed. -/
theorem discClockAmbientCentre_hasFDerivAt_parameters
    {p : ClockPoint} (hp : p ∈ discClockDomain) :
    HasFDerivAt (fun a : ℝ × ℝ ↦ discClockAmbientCentre R (a, p.2))
      ((fderiv ℝ (discClockAmbientCentre R) p).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Point)) p.1 := by
  have hC := ((contDiffOn_discClockAmbientCentre R).contDiffAt
    (isOpen_discClockDomain.mem_nhds hp)).differentiableAt (by simp)
  have hk : HasFDerivAt (fun a : ℝ × ℝ ↦ (a, p.2))
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Point) p.1 := by
    convert (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Point).hasFDerivAt.add_const
      ((0 : ℝ × ℝ), p.2) using 1
    funext a
    simp
  exact hC.hasFDerivAt.comp p.1 hk

section OriginalTube

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
  (node ε : ℝ) (hε : 0 < ε)
  (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
  (hTube : S.compactTube = trineSpatialCompactTube (TrineFace.preglue b node hε)
    (R.transport node ε hε))

include hTube

/-- The finite formula used by the clocks is the entire unchanged
original tube at the point, not just its zero value. -/
theorem discClockAmbient_tube_eq (hεL : 0 < εL) (hπ : εL < Real.pi)
    (p : Point) (hp : p ∈ Floer.closedStrip) (v : Fibre) :
    trineSpatialResidualAmbient (discClockReference b)
      (discClockFeatures R ((node, ε), p), v) = trineSpatialInclusion (S.tube (p, v)) := by
  rw [discClockFormula_eq_actual b hεL hπ node ε hε,
    discClockFeatures_eq_actual R hεL hπ node ε hε p hp]
  exact trineSpatial_literal_ambient_tube _ _ S hTube p v

/-- The differential inverted by the clock reader is literally the
original tube's physical fibre differential. -/
theorem discClock_fibreDerivative_eq_actual (hεL : 0 < εL) (hπ : εL < Real.pi)
    (p : Point) (hp : p ∈ Floer.closedStrip) :
    fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
        (discClockFeatures R ((node, ε), p), 0) =
      fderiv ℝ (fun v : Fibre ↦ trineSpatialInclusion (S.tube (p, v))) 0 := by
  have hEq : (fun v : Fibre ↦ trineSpatialResidualAmbient (discClockReference b)
      (discClockFeatures R ((node, ε), p), v)) =
      (fun v : Fibre ↦ trineSpatialInclusion (S.tube (p, v))) :=
    funext (discClockAmbient_tube_eq R node ε hε S hTube hεL hπ p hp)
  have hD := hasFDerivAt_fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
    (p := (discClockFeatures R ((node, ε), p), (0 : Fibre)))
    ((contDiff_trineSpatialResidualAmbient (discClockReference b)).differentiable (by simp) _)
  rw [hEq] at hD
  exact hD.fderiv.symm

/-- Every native fibre vector is read back exactly after its original
physical differential. This ties the clocks to the retained W frame. -/
theorem discClockRead_actual_leftInverse (hεL : 0 < εL) (hπ : εL < Real.pi)
    (p : Point) (hp : p ∈ Floer.openStrip) (v : Fibre) :
    discClockRead R ((node, ε), p)
      (fderiv ℝ (fun w : Fibre ↦ trineSpatialInclusion (S.tube (p, w))) 0 v) = v := by
  rw [← discClock_fibreDerivative_eq_actual R node ε hε S hTube hεL hπ p
    (Ioo_subset_Icc_self hp)]
  exact discClockRead_leftInverse R hεL hπ
    (show ((node, ε), p) ∈ discClockDomain from ⟨⟨mem_univ _, hε⟩, hp⟩) v

end OriginalTube

end JainFirst.Unconditional.DiscPhysicalNormalization
