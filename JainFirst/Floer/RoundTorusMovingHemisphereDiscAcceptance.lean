module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAcceptanceNeighborhood
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedOrbit
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedBoundary
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSectionPhysical
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedVariation
public import JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.DiscPotential
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAcceptanceOperators
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedOrbitRaw
import all JainFirst.Native.BlockF2Branes

/-! The exact original classwise V2 endpoint acceptance in one chosen
moving lower Clifford hemisphere with two constant equator factors. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 155000

open JainFirst.Native.Slice.Block

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "V" => (Fin 3 → EuclideanSpace ℝ (Fin 1))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "β" => roundTorusMovingHemisphereDiscClass
local notation "Q" => DiscModuli (L := T) J₀ 1 β
local notation "M" => MarkedDisc (L := T) J₀ 1 β
local notation "B" => lowerBrane (0 : ℝ)
local notation "C" => (Fin 3 → Circle)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "Z" => RoundTorusMovingHemisphereDiscIndexedZero
local notation "z₀" => roundTorusMovingHemisphereDiscIndexedZeroOrigin
local notation "σ" => roundTorusMovingHemisphereDiscIndexedSlice
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "fr" => roundTorusMovingHemisphereDiscIndexedFrame
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "or" => roundTorusMovingHemisphereDiscIndexedOrbit
local notation "f" => roundTorusMovingHemisphereDiscIndexedSection
local notation "mk" => roundTorusMovingHemisphereDiscMarkedReference
local notation "a(" p ")" => roundTorusMovingHemisphereDiscPointCoordinates p
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "Y" => Lp E q μ
local notation "planes" => roundTorusMovingHemisphereDiscIndexedPlanes
local notation "A" => roundTorusMovingHemisphereDiscIndexedResidual (q := q)
local notation "S" => roundTorusMovingHemisphereDiscIndexedSlicedResidual

private theorem roundTorusMovingHemisphereDiscAcceptance_map_zero (hq : 2 < q) (p : T) :
    u hq a(p) 0 = (mk p).map.val.toFun := by
  funext z i
  rw [roundTorusMovingHemisphereDiscIndexedMap_apply, (G).map_zero]
  change ![roundTorusMovingHemisphereDiscNativeMap hq (a(p) 0) 0 z,
    roundDiscEquatorNativeMap hq (a(p) 1) 0 z, roundDiscEquatorNativeMap hq (a(p) 2) 0 z] i = _
  rw [roundTorusMovingHemisphereDiscNativeMap_zero, roundDiscEquatorNativeMap_zero,
    roundDiscEquatorNativeMap_zero]
  rw [roundTorusMovingHemisphereDiscMarkedReference_map]
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency true in
/-- At every actual evaluation point in the unrotated lower Clifford
support, the literal complete V2 endpoint predicate holds in the one
selected moving `(0,false)` class. No regularity, quotient, or lifted
evaluation hypothesis is supplied. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance (hq : 2 < q) (p : T) :
    DiscEndpointClasswiseAcceptance (L := T) B J₀ β p (q : ℝ≥0∞) := by
  have hqA : JainFirst.NativeInterface.AdmissibleExponent (q : ℝ≥0∞) :=
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  refine ⟨roundTorusMovingHemisphereDiscLower_support, hqA, ?_⟩
  intro v
  let m := u hq a(p)
  let t := fr hq a(p)
  let r := mk p
  let f₀ := f hq
  let slice := σ hq
  have heq : (Quotient.mk _ r : Q) = v.val :=
    roundTorusMovingHemisphereDiscMarkedEval_injective
      ((roundTorusMovingHemisphereDiscMarkedReference_eval p).trans v.property.symm)
  obtain ⟨D⟩ := exists_roundTorusMovingHemisphereDiscEndpointNeighborhood hq p
  have fz : f₀ 0 = 0 := roundTorusMovingHemisphereDiscIndexedSection_zero hq
  refine ⟨r, heq, roundTorusMovingHemisphereDiscMarkedReference_mark p, planes,
    D.source, D.core, m, t, f₀, slice, or hq 0, or hq 1, D.open_source, D.zero_core, D.core_subset, D.core_dense,
    roundTorusMovingHemisphereDiscAcceptance_map_zero hq p,
    (contDiff_roundTorusMovingHemisphereDiscIndexedSection hq).contDiffOn,
    fz, D.tube, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h₁, h₂, h₃⟩ := D.view_core x hx
    exact roundTorusMovingHemisphereDiscIndexedSection_ae_physical hq a(p) h₁ h₂ h₃
  · intro x hx z hz v'
    exact roundTorusMovingHemisphereDiscIndexedFrame_boundary hq a(p) (D.view_source (D.core_subset hx)) ⟨z, hz⟩ v'
  · intro x hx ξ v' hξ hv' z hz
    exact roundTorusMovingHemisphereDiscIndexedVariation hq a(p) (D.view_source (D.core_subset hx)) v' hξ hv' ⟨z, hz⟩
  · obtain ⟨C', hC', hB⟩ := exists_roundTorusMovingHemisphereDiscIndexedFrame_bounds hq a(p)
    exact ⟨C', hC', fun x hx ↦ hB x (D.view_source hx)⟩
  · exact roundTorusMovingHemisphereDiscIndexedOrbit_raw_physical hq a(p) 0
  · exact roundTorusMovingHemisphereDiscIndexedOrbit_raw_physical hq a(p) 1
  · exact (roundTorusMovingHemisphereDiscIndexedSlice_orbits hq).1
  · exact (roundTorusMovingHemisphereDiscIndexedSlice_orbits hq).2
  · exact ⟨D.quotient, D.quotient_source, D.quotient_target, D.quotient_read⟩
  · refine ⟨a(p), D.eval, D.eval_center, D.eval_read, ?_⟩
    have hDim : Module.finrank ℝ (BraneData.modelSpace B) = 3 := by
      change Module.finrank ℝ V = 3
      simp [Module.finrank_pi_fintype]
    obtain ⟨hF, hI, _⟩ := roundTorusMovingHemisphereDiscIndexedResidual_regular hq
    obtain ⟨hS, hSI, hSS, _⟩ := roundTorusMovingHemisphereDiscIndexedSliced_regular hq
    exact roundTorusMovingHemisphereDisc_endpointOperators (X := U) («Y» := Y) («E» := V)
      f₀ A slice.ker D.eval (or hq 0) (or hq 1) (Module.finrank ℝ (BraneData.modelSpace B))
      (hasFDerivAt_roundTorusMovingHemisphereDiscIndexedSection hq) D.eval_derivative
      (roundTorusMovingHemisphereDiscIndexedOrbit_kernel hq 0) (roundTorusMovingHemisphereDiscIndexedOrbit_kernel hq 1)
      hF (by rw [hDim]; exact hI) hS (by rw [hDim]; exact hSI) hSS D.eval_onto

end JainFirst.NativeInterface.V2
