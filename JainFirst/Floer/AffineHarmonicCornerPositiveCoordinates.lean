module

public import JainFirst.Floer.AffineCornerGaugeCoordinates
public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
public import JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.AffineHarmonicBodyParameters

/-! Coordinate and first-mark formulas for the actual positive harmonic corner gauges. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "d" => (fun p : Param ↦ T.bodyDomains hT (Prod.snd p))
local notation "U" => (fun p : Param ↦ T.withComponentDomains (d p))
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (d p))
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "positiveQ" => T.affineBodyCompressedParametersWith_positive hT R

variable (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)

local notation "q" => Q p
local notation "hn" => (fun e ↦ Iff.mpr (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e) (hp e))
local notation "A" => affineContract (U q) (hU q) q hn
local notation "W" => EdgeSetContraction.tree (AffineContraction.contraction A)

/-- The actual normalized parent corner gauge in the selected harmonic chart. -/
@[expose] def affineHarmonicNormalizedCornerGauge (v : Fin ((W).edges+1)) (r : Param) (hr : SewingPositive r) :
    DiscAutomorphism :=
  (T.affineBodyCornerGauge hT q (Q r) hn (positiveQ r hr) v).trans
    (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT (Q r) (positiveQ r hr)))

def affineHarmonicCornerForwardAffine (w : Fin ((W).edges+1)) (r : Param) (hr : SewingPositive r) :
    BoundaryAffine :=
  (T.affineBodyCornerForwardAffine hT q (Q r) hn (positiveQ r hr) w).trans
    (stableNormalizationAffine (T.affineBodyPositiveDomain hT (Q r) (positiveQ r hr)) (T.sewnArity_stable hT))

def affineHarmonicCornerPulledCoordinate (w : Fin ((W).edges+1)) (r : Param) (hr : SewingPositive r) :
    Fin T.sewnArity → ℝ :=
  T.affineBodyCornerPulledCoordinate hT q (Q r) hn (positiveQ r hr) w

variable (w : Fin ((((T.withComponentDomains
    (T.bodyDomains hT (T.affineHarmonicBodyCompressedParameters hT p).2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT (T.affineHarmonicBodyCompressedParameters hT p).2))
      (T.affineHarmonicBodyCompressedParameters hT p)
      (fun e ↦ (T.affineBodyCompressedParametersWith_nonneg_iff hT
        (T.affineHarmonicBodyEndRadii hT) p e).mpr (hp e))).contraction.tree.edges) + 1))
  (r : SewingParameters T.edges T.bodyCount) (hr : SewingPositive r)

local notation "rawParent" => T.affineBodyPositiveDomain hT (Q r) (positiveQ r hr)
local notation "stable" => T.sewnArity_stable hT
local notation "Pdom" => SewingPatch.parentDomain (C (0 : Fin (T.edges+1))) r
local notation "G" => T.affineHarmonicNormalizedCornerGauge hT p hp w r hr

theorem affineHarmonicCorner_parentDomain :
    Pdom = (stableNormalizedDomain stable rawParent).val :=
  (T.affineNormalizedCenteredSewingPatch_parent hT 0 r).trans
    (congrArg Subtype.val (T.affineNormalizedBodyParent_positive hT (Q r) (positiveQ r hr)))

local notation "F" => T.affineHarmonicCornerForwardAffine hT p hp w r hr
local notation "x" => T.affineHarmonicCornerPulledCoordinate hT p hp w r hr

theorem affineHarmonicCornerPulledCoordinate_strictMono : StrictMono x :=
  T.affineBodyCornerPulledCoordinate_strictMono hT q (Q r) hn (positiveQ r hr) w

theorem affineHarmonicCornerForwardAffine_coordinate (i : Fin T.sewnArity) :
    finiteCoordinate Pdom i = (F).scale * x i + (F).offset := by
  rw [T.affineHarmonicCorner_parentDomain hT r hr]
  exact (T.affineBodyCornerNormalizedForwardAffine_coordinate hT q (Q r) hn (positiveQ r hr) w stable i).symm

theorem affineHarmonicNormalizedCornerGauge_output :
    (G).invFun ((Pdom).puncture 0) = ((W).domain w).puncture 0 := by
  rw [T.affineHarmonicCorner_parentDomain hT r hr]
  unfold affineHarmonicNormalizedCornerGauge
  change (T.affineBodyCornerGauge hT q (Q r) hn (positiveQ r hr) w).invFun
    ((stableNormalizer stable rawParent).invFun ((stableNormalizedDomain stable rawParent).val.puncture 0)) = _
  rw [stableNormalizer_inv_puncture]
  exact T.affineBodyCornerGauge_output hT q (Q r) hn (positiveQ r hr) w

theorem affineHarmonicNormalizedCornerGauge_forward_coordinate {z : ℂ} (hz : z ∈ closedDisc)
    (h0 : z ≠ ((W).domain w).puncture 0) :
    outputHalfPlaneCoordinate Pdom ((G).toFun z) =
      ((F).scale : ℂ) * outputHalfPlaneCoordinate ((W).domain w) z + ((F).offset : ℂ) := by
  rw [T.affineHarmonicCorner_parentDomain hT r hr]
  exact T.affineBodyCornerNormalizedGauge_outputCoordinate hT q (Q r) hn (positiveQ r hr) w stable hz h0

/-- The physical parent coordinate reads back through the very same actual
corner gauge at every closed point of its positive punctured surface. -/
theorem affineHarmonicNormalizedCornerGauge_inverse_coordinate {z : ℂ} (hz : z ∈ (Pdom).surface) :
    outputHalfPlaneCoordinate Pdom z =
      ((F).scale : ℂ) * outputHalfPlaneCoordinate ((W).domain w) ((G).invFun z) + ((F).offset : ℂ) := by
  let g := G
  have hzG := g.mapsTo_closed_inv hz.1
  have hAway : g.invFun z ≠ ((W).domain w).puncture 0 := by
    intro he
    have h0 := T.affineHarmonicNormalizedCornerGauge_output hT p hp w r hr
    have hEq : g.invFun z = g.invFun ((Pdom).puncture 0) := he.trans h0.symm
    have ht := g.inverse.2.injOn hz.1 (Metric.sphere_subset_closedBall ((Pdom).puncture_mem_discBoundary 0)) hEq
    exact hz.2 ⟨0,ht.symm⟩
  have h := T.affineHarmonicNormalizedCornerGauge_forward_coordinate hT p hp w r hr hzG hAway
  rw [g.inverse.2 hz.1] at h
  exact h

theorem affineHarmonicNormalizedCornerGauge_framed_parentMark (i : Fin T.sewnArity) :
    (outputFrame ((W).domain w)).toFun ((G).invFun ((Pdom).puncture i.succ)) =
      realBoundaryPoint (x i) := by
  rw [T.affineHarmonicCorner_parentDomain hT r hr]
  unfold affineHarmonicNormalizedCornerGauge
  change (outputFrame ((W).domain w)).toFun
    ((T.affineBodyCornerGauge hT q (Q r) hn (positiveQ r hr) w).invFun
      ((stableNormalizer stable rawParent).invFun ((stableNormalizedDomain stable rawParent).val.puncture i.succ))) = _
  rw [stableNormalizer_inv_puncture,
    T.affineBodyCornerPulledCoordinate_puncture hT q (Q r) hn (positiveQ r hr) w i]
  exact (outputFrame ((W).domain w)).inverse.2
    (realBoundaryPoint_mem_closed (T.affineBodyCornerPulledCoordinate hT q (Q r) hn (positiveQ r hr) w i))

end JainFirst.NativeInterface.V2.DomainTree
