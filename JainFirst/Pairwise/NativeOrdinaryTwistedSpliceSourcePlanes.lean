module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceTwist
public import JainFirst.Native.BlockF2FibreTransport
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground

/-!
# Literal restored trace planes in the constant twisted model

The restored and neck-continuous transports have the same matrices, map
and axes by the retained family record. We use this equality of actual
data, never a new realization. A constant orthogonal twist of the model
has no derivative terms in the weighted raw jets. Its literal weighted
source equivalence is retained before any local gauge is applied.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open JainFirst.Native.Slice.Block (stripFibreTransport stripFibreTransport_ae)
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval

local instance retainedSpliceSourceExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem compatibleCore_eq_of_map_eq {V E : Type} [Fintype E] {G : Graph V E}
    {s : Finset E} {a b : MixedStageCompatibleCoreMap G s} (h : a.map = b.map) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem sphereTransport_eq_of_pointwise_matrix_eq {f : C(Square, UnitSphere)}
    {T U : SphereStripTransport f} (h : ∀ q : Square, T.matrix q = U.matrix q) : T = U := by
  have hM : T.matrix = U.matrix := ContinuousMap.ext h
  cases T
  cases U
  cases hM
  rfl

private theorem productTransport_eq_of_pointwise_matrix_eq {D : Type} [Fintype D]
    {f : C(Square, D → UnitSphere)} {T U : StripProductTransport f}
    (h : ∀ d : D, ∀ q : Square, (T.coords d).matrix q = (U.coords d).matrix q) : T = U := by
  have hc : T.coords = U.coords := funext (fun d ↦ sphereTransport_eq_of_pointwise_matrix_eq (h d))
  cases T
  cases U
  cases hc
  rfl

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)

/-- The actual planes of the restored chart on the retained original ray. -/
def literalPlanes (R : NeckRay W) : Planes := (W.restored R.val R.property).nativeChart.planes

/-- The literal planes are pinned by the same map, axes and transport
matrices whose continuity is retained, independently of the restored
coordinate radius or domain. -/
theorem literalPlanes_eq_neckCore (R : NeckRay W) :
    literalPlanes W R = mixedStageCompatibleCoreSpatialPlanes G φ W.axes (neckCore W R) (T R) := by
  let B := W.restored R.val R.property
  let c := FullPhysicalPreglue.core G (B.construction.physical G φ P)
  let c' := neckCore W R
  have hm : c = c' := compatibleCore_eq_of_map_eq (W.restored_map R.val R.property)
  have ha : B.auxiliaryAxes = W.axes := (W.restored_framed R.val R.property).1
  have hT : ∀ d : Dart E, ∀ q : Square,
      (B.transport.coords d).matrix q = ((T R).coords d).matrix q :=
    W.restored_transport R.val R.property
  suffices h : ∀ (m n : MixedStageCompatibleCoreMap G s) (a b : Dart E → Vec3)
      (L : StripProductTransport (m.straightened a)) (K : StripProductTransport (n.straightened b)),
      m = n → a = b → (∀ d q, (L.coords d).matrix q = (K.coords d).matrix q) →
        mixedStageCompatibleCoreSpatialPlanes G φ a m L = mixedStageCompatibleCoreSpatialPlanes G φ b n K by
    change mixedStageCompatibleCoreSpatialPlanes G φ B.auxiliaryAxes c B.transport = _
    exact h c c' B.auxiliaryAxes W.axes B.transport (T R) hm ha hT
  intro m n a b L K hmn hab hMatrix
  subst n
  subst b
  cases productTransport_eq_of_pointwise_matrix_eq hMatrix
  rfl

/-- The actual ambient direction read through the restored chart's own
original physical frame. The twist is chosen once from the original neck
family, independently of any base-neck gauge. -/
def restoredTwistedAmbient (R : NeckRay W) (q : Square) (x : Fibre) : Dart E → Vec3 :=
  (W.restored R.val R.property).transport.ambientTangentFrame q (cornerTwist (T R) x)

theorem restoredTwistedAmbient_eq_neckCore (R : NeckRay W) (q : Square) (x : Fibre) :
    restoredTwistedAmbient W R q x = (T R).ambientTangentFrame q (cornerTwist (T R) x) := by
  let B := W.restored R.val R.property
  let c := FullPhysicalPreglue.core G (B.construction.physical G φ P)
  let c' := neckCore W R
  have hm : c = c' := compatibleCore_eq_of_map_eq (W.restored_map R.val R.property)
  have ha : B.auxiliaryAxes = W.axes := (W.restored_framed R.val R.property).1
  have hT : ∀ d : Dart E, ∀ z : Square,
      (B.transport.coords d).matrix z = ((T R).coords d).matrix z :=
    W.restored_transport R.val R.property
  suffices h : ∀ (m n : MixedStageCompatibleCoreMap G s) (a b : Dart E → Vec3)
      (L : StripProductTransport (m.straightened a)) (K : StripProductTransport (n.straightened b)),
      m = n → a = b → (∀ d z, (L.coords d).matrix z = (K.coords d).matrix z) →
        L.ambientTangentFrame q (cornerTwist K x) = K.ambientTangentFrame q (cornerTwist K x) from
    h c c' B.auxiliaryAxes W.axes B.transport (T R) hm ha hT
  intro m n a b L K hmn hab hMatrix
  subst n
  subst b
  cases productTransport_eq_of_pointwise_matrix_eq hMatrix
  rfl

theorem continuous_restoredTwistedAmbient (hW : NeckContinuousFrames W) (x : Fibre) :
    Continuous (fun p : NeckRay W × Square ↦ restoredTwistedAmbient W p.1 p.2 x) :=
  (continuous_neckCore_twisted_ambient W hW x).congr fun p ↦
    (restoredTwistedAmbient_eq_neckCore W p.1 p.2 x).symm

/-- The original model twist acts on all three raw jets with no new
terms. The trace condition is read in its exact inverse image. -/
def twistedPlanes (R : NeckRay W) : Planes :=
  fun b t ↦ (literalPlanes W R b t).comap (cornerTwist (T R)).toLinearEquiv.toLinearMap

theorem cornerTwist_maps (R : NeckRay W) (b : Bool) (t : ℝ) :
    MapsTo (cornerTwist (T R)) (twistedPlanes W R b t) (literalPlanes W R b t) := by
  intro x hx
  exact hx

theorem cornerTwist_symm_maps (R : NeckRay W) (b : Bool) (t : ℝ) :
    MapsTo (cornerTwist (T R)).symm (literalPlanes W R b t) (twistedPlanes W R b t) := by
  intro x hx
  change cornerTwist (T R) ((cornerTwist (T R)).symm x) ∈ literalPlanes W R b t
  rwa [LinearIsometryEquiv.apply_symm_apply]

/-- The constant pointwise twist is an isomorphism from the twisted to
the literal original weight-δ source. -/
def literalSourceTwist (R : NeckRay W) :
    StripW1p δ (twistedPlanes W R) 4 ≃L[ℝ] StripW1p δ (literalPlanes W R) 4 :=
  stripFibreTransport (cornerTwist (T R)).toContinuousLinearEquiv δ
    (twistedPlanes W R) (literalPlanes W R)
    (cornerTwist_maps W R) (cornerTwist_symm_maps W R) 4

/-- Pointwise application to the three literal weighted raw jet slots. -/
theorem literalSourceTwist_ae (R : NeckRay W) (x : StripW1p δ (twistedPlanes W R) 4) :
    (literalSourceTwist W R x).val =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ (cornerTwist (T R) (x.val z).1, cornerTwist (T R) (x.val z).2.1,
        cornerTwist (T R) (x.val z).2.2) := by
  unfold literalSourceTwist
  exact stripFibreTransport_ae (cornerTwist (T R)).toContinuousLinearEquiv δ
    (twistedPlanes W R) (literalPlanes W R)
    (cornerTwist_maps W R) (cornerTwist_symm_maps W R) 4 x

/-- The constant real twist is exactly isometric for the original
two-ended weighted Sobolev norm, not just boundedly invertible. -/
theorem norm_literalSourceTwist (R : NeckRay W) (x : StripW1p δ (twistedPlanes W R) 4) :
    ‖literalSourceTwist W R x‖ = ‖x‖ := by
  change ‖(literalSourceTwist W R x).val‖ = ‖x.val‖
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  let f : Lp (Fibre × Fibre × Fibre) 4 (volume.restrict Floer.openStrip) :=
    (literalSourceTwist W R x).val
  let g : Lp (Fibre × Fibre × Fibre) 4 (volume.restrict Floer.openStrip) := x.val
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
    (by
      filter_upwards [literalSourceTwist_ae W R x] with z hz
      change ‖(literalSourceTwist W R x).val z‖ = ‖x.val z‖
      rw [hz]
      simp only [Prod.norm_def, LinearIsometryEquiv.norm_map])

/-- Restrict or reparametrize a constructed gauge, without finding a new
neighborhood or selecting any new coefficient value. In particular
passing to a later ray restricts the same original gauges. -/
def restrictGaugeAlong {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {p : α → Planes} (i : β → α) (hi : Continuous i) (a : β)
    (A : ContinuousWeightedSourceGaugeFamily p (i a)) :
    ContinuousWeightedSourceGaugeFamily (p ∘ i) a := by
  let U := i ⁻¹' A.neighborhood
  let l : U → A.neighborhood := fun r ↦ ⟨i r.val, r.property⟩
  have hl : Continuous l := (hi.comp continuous_subtype_val).subtype_mk _
  exact {
    neighborhood := U
    isOpen_neighborhood := A.isOpen_neighborhood.preimage hi
    base_mem := A.base_mem
    gauge := fun r ↦ A.gauge (l r)
    forwardField := A.forwardField ∘ l
    longitudinalField := A.longitudinalField ∘ l
    transverseField := A.transverseField ∘ l
    inverseField := A.inverseField ∘ l
    inverseLongitudinalField := A.inverseLongitudinalField ∘ l
    inverseTransverseField := A.inverseTransverseField ∘ l
    continuous_forward := A.continuous_forward.comp hl
    continuous_longitudinal := A.continuous_longitudinal.comp hl
    continuous_transverse := A.continuous_transverse.comp hl
    continuous_inverse := A.continuous_inverse.comp hl
    continuous_inverseLongitudinal := A.continuous_inverseLongitudinal.comp hl
    continuous_inverseTransverse := A.continuous_inverseTransverse.comp hl
    forward_apply := fun r ↦ A.forward_apply (l r)
    longitudinal_apply := fun r ↦ A.longitudinal_apply (l r)
    transverse_apply := fun r ↦ A.transverse_apply (l r)
    inverse_apply := fun r ↦ A.inverse_apply (l r)
    inverseLongitudinal_apply := fun r ↦ A.inverseLongitudinal_apply (l r)
    inverseTransverse_apply := fun r ↦ A.inverseTransverse_apply (l r)
    base_forward := A.base_forward }

/-- The six coefficient fields are measured in the twisted common model,
while the literal source equivalence has the original planes and weight. -/
def literalSourceGauge (a : NeckRay W) (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)
    (R : A.neighborhood) (hδ : 0 ≤ δ) :
    StripW1p δ (literalPlanes W a) 4 ≃L[ℝ] StripW1p δ (literalPlanes W R.val) 4 :=
  ((literalSourceTwist W a).symm.trans ((A.gauge R).sourceEquiv δ hδ 4)).trans
    (literalSourceTwist W R.val)

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalPlanes_eq_neckCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalPlanes_eq_neckCore

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalSourceTwist_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalSourceTwist_ae

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalSourceGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalSourceGauge
