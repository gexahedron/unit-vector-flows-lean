module

public import JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment
public import JainFirst.Pairwise.TrineSpatialCompatiblePrincipal
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# Compact projections onto the actual trine boundary traces

The physical boundary axes give an injective frame at every point of the
compactified boundary. A fixed Euclidean readout therefore gives a
continuous family of orthogonal projections. Conjugation by the readout
returns projections on the original normed fibre, with precisely the
original trace planes as their ranges.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Fibre" => TrineArcFibre
local notation "Square" => ChordInterval × ChordInterval
local notation "R³" => Fin 3 → ℝ
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
attribute [local instance] complexEuclideanRealInnerProduct

variable (f : C(Square, TrineProduct))
  (T : StripProductTransport (trineSpatialIndexedMap f))
  (e : Fibre ≃L[ℝ] H)
  (hEdge : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (trineArcBrane j).support)

/-- The literal three physical boundary axes in one fixed Hilbert readout. -/
def trineSpatialGluingTraceProjectionFrame (j : Bool) (t : I) : R³ →L[ℝ] H :=
  e.toContinuousLinearMap.comp
    (trineSpatialIndexAxisGram f (trineSpatialBoundaryVelocity j)
      (trineSpatialFeatures f T (t, edge j)))

theorem continuous_trineSpatialGluingTraceProjectionFrame (j : Bool) :
    Continuous (trineSpatialGluingTraceProjectionFrame f T e j) := by
  have hF : Continuous (fun t : I ↦ trineSpatialFeatures f T (t, edge j)) :=
    (trineSpatialFeatures f T).continuous.comp (continuous_id.prodMk continuous_const)
  have hG := (contDiffOn_trineSpatialIndexAxisGram f (trineSpatialBoundaryVelocity j)
    (contDiff_trineSpatialBoundaryVelocity j)).continuousOn.comp_continuous hF
      (fun t ↦ trineSpatialFeatures_mem_indexGramDomain f T (t, edge j))
  exact continuous_const.clm_comp hG

theorem trineSpatialGluingTraceProjectionFrame_range_and_injective (j : Bool) (t : I) :
    (trineSpatialGluingTraceProjectionFrame f T e j t).range =
        (trineSpatialIndexCompactTracePlane f T hEdge j t).map e.toLinearMap ∧
      Injective (trineSpatialGluingTraceProjectionFrame f T e j t) := by
  have hG := trineSpatialIndexAxisGram_range_and_injective f T hEdge j t
    (trineSpatialBoundaryVelocity j)
    (trineSpatialTangentAt_exists_boundaryAxes j (f (t, edge j)))
  refine ⟨?_, e.injective.comp hG.2⟩
  change (e.toLinearMap.comp
    (trineSpatialIndexAxisGram f (trineSpatialBoundaryVelocity j)
      (trineSpatialFeatures f T (t, edge j))).toLinearMap).range = _
  rw [LinearMap.range_comp, hG.1]

/-- The orthogonal projection in the fixed Hilbert readout extends
continuously over both compactified strip ends. -/
def trineSpatialGluingTraceProjectionHilbert (j : Bool) : C(I, H →L[ℝ] H) :=
  ⟨fun t ↦ ((trineSpatialIndexCompactTracePlane f T hEdge j t).map
      e.toLinearMap).starProjection, by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hA : ContinuousAt (trineSpatialGluingTraceProjectionFrame f T e j) t :=
      (continuous_trineSpatialGluingTraceProjectionFrame f T e j).continuousAt
    have h := hA.starProjection_range
      (trineSpatialGluingTraceProjectionFrame_range_and_injective f T e hEdge j t).2
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    exact congrArg (fun S : Submodule ℝ H ↦ S.starProjection)
      (trineSpatialGluingTraceProjectionFrame_range_and_injective f T e hEdge j r).1.symm⟩

/-- The compact projection on the native product-norm fibre. The fixed
readout is used only for the construction of the projection. -/
def trineSpatialGluingTraceProjectionWithReadout (j : Bool) : C(I, Fibre →L[ℝ] Fibre) :=
  ⟨fun t ↦ e.symm.toContinuousLinearMap.comp
      ((trineSpatialGluingTraceProjectionHilbert f T e hEdge j t).comp e.toContinuousLinearMap),
    continuous_const.clm_comp
      ((trineSpatialGluingTraceProjectionHilbert f T e hEdge j).continuous.clm_comp continuous_const)⟩

theorem trineSpatialGluingTraceProjectionWithReadout_apply (j : Bool) (t : I) (v : Fibre) :
    trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t v =
      e.symm (((trineSpatialIndexCompactTracePlane f T hEdge j t).map
        e.toLinearMap).starProjection (e v)) := rfl

theorem trineSpatialGluingTraceProjectionWithReadout_mem (j : Bool) (t : I) (v : Fibre) :
    trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t v ∈
      trineSpatialIndexCompactTracePlane f T hEdge j t := by
  obtain ⟨w, hw, he⟩ := ((trineSpatialIndexCompactTracePlane f T hEdge j t).map
    e.toLinearMap).starProjection_apply_mem (e v)
  rw [trineSpatialGluingTraceProjectionWithReadout_apply, ← he]
  change e.symm (e w) ∈ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hw

theorem trineSpatialGluingTraceProjectionWithReadout_eq_self (j : Bool) (t : I)
    {v : Fibre} (hv : v ∈ trineSpatialIndexCompactTracePlane f T hEdge j t) :
    trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t v = v := by
  have hev : e v ∈ (trineSpatialIndexCompactTracePlane f T hEdge j t).map e.toLinearMap :=
    ⟨v, hv, rfl⟩
  rw [trineSpatialGluingTraceProjectionWithReadout_apply,
    Submodule.starProjection_eq_self_iff.mpr hev]
  exact e.symm_apply_apply v

theorem trineSpatialGluingTraceProjectionWithReadout_range (j : Bool) (t : I) :
    (trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t).range =
      trineSpatialIndexCompactTracePlane f T hEdge j t := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact trineSpatialGluingTraceProjectionWithReadout_mem f T e hEdge j t w
  · intro hv
    exact ⟨v, trineSpatialGluingTraceProjectionWithReadout_eq_self f T e hEdge j t hv⟩

theorem trineSpatialGluingTraceProjectionWithReadout_idempotent (j : Bool) (t : I) :
    (trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t).comp
        (trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t) =
      trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t := by
  apply ContinuousLinearMap.ext
  intro v
  exact trineSpatialGluingTraceProjectionWithReadout_eq_self f T e hEdge j t
    (trineSpatialGluingTraceProjectionWithReadout_mem f T e hEdge j t v)

theorem norm_trineSpatialGluingTraceProjectionWithReadout_le (j : Bool) (t : I) :
    ‖trineSpatialGluingTraceProjectionWithReadout f T e hEdge j t‖ ≤
      ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ := by
  calc
    _ ≤ ‖e.symm.toContinuousLinearMap‖ *
        ‖(trineSpatialGluingTraceProjectionHilbert f T e hEdge j t).comp
          e.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ *
        (‖trineSpatialGluingTraceProjectionHilbert f T e hEdge j t‖ *
          ‖e.toContinuousLinearMap‖) := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖e.symm.toContinuousLinearMap‖ *
        (1 * ‖e.toContinuousLinearMap‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le _)
            (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [one_mul]

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- The canonical actual-strip projection uses its already constructed
reference readout and its genuine boundary support. -/
def trineSpatialGluingTraceProjection (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (j : Bool) :
    C(I, Fibre →L[ℝ] Fibre) :=
  trineSpatialGluingTraceProjectionWithReadout u.map T
    (trineSpatialReferenceCoordinates u.map T D) (trineMaslovStripSupport u) j

theorem trineSpatialGluingTraceProjection_range (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (j : Bool) (s : ℝ) :
    (trineSpatialGluingTraceProjection u T j (stripParameter s)).range =
      trineSpatialPlanes u.map T (trineSpatialStripEdges u) j s :=
  trineSpatialGluingTraceProjectionWithReadout_range u.map T
    (trineSpatialReferenceCoordinates u.map T D) (trineMaslovStripSupport u) j (stripParameter s)

theorem trineSpatialGluingTraceProjection_idempotent (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (j : Bool) (t : I) :
    (trineSpatialGluingTraceProjection u T j t).comp
        (trineSpatialGluingTraceProjection u T j t) = trineSpatialGluingTraceProjection u T j t :=
  trineSpatialGluingTraceProjectionWithReadout_idempotent u.map T
    (trineSpatialReferenceCoordinates u.map T D) (trineMaslovStripSupport u) j t

end JainFirst.Pairwise.TrineAmbient
