module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedQuotient
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedPhase
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAcceptanceRestrictions
import all Mathlib.Analysis.Complex.Circle

/-! A common actual open neighbourhood for the tubular map, the original
marked quotient, and the literal curved-boundary evaluation. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 90000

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
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "f" => roundTorusMovingHemisphereDiscIndexedSection
local notation "mk" => roundTorusMovingHemisphereDiscMarkedReference
local notation "a(" p ")" => roundTorusMovingHemisphereDiscPointCoordinates p
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "planes" => roundTorusMovingHemisphereDiscIndexedPlanes
local notation "S" => roundTorusMovingHemisphereDiscIndexedSlicedResidual

/-- The tube, quotient and lifted evaluation use one and the same open
source and represented dense smooth core. -/
structure RoundTorusMovingHemisphereDiscEndpointNeighborhood (hq : 2 < q) (p : T) where
  source : Set U
  core : Set U
  open_source : IsOpen source
  zero_core : 0 ∈ core
  core_subset : core ⊆ source
  core_dense : source ⊆ closure core
  view_source : source ⊆ roundTorusMovingHemisphereDiscIndexedAmbientRegion hq
  view_core : ∀ x ∈ core, (G x).1 ∈ roundTorusMovingHemisphereDiscNativeCore hq ∧
    (G x).2.1 ∈ roundDiscEquatorNativeCore hq ∧ (G x).2.2 ∈ roundDiscEquatorNativeCore hq
  tube : RoundTorusMovingHemisphereDiscEndpointTube source core (u hq a(p))
  quotient : OpenPartialHomeomorph (Z hq) Q
  quotient_source : quotient.source = {x | x.val.val ∈ source}
  quotient_target : Quotient.mk _ (mk p) ∈ quotient.target
  quotient_read : ∀ (x : (σ hq).ker), x.val ∈ source → ∀ hx : f hq x.val = 0,
    ∃ w : M, w.mark 0 = ⟨1, by simp⟩ ∧ EqOn w.map.val.toFun (u hq a(p) x.val) K ∧
      quotient ⟨x, hx⟩ = Quotient.mk _ w
  eval : (σ hq).ker → V
  eval_center : (B).embedding a(p) = p.val
  eval_read : ∀ x : (σ hq).ker, x.val ∈ source → ∃ z : C,
    (B).embedding z = u hq a(p) x.val 1 ∧ z ∈ (extChartAt LowerModel a(p)).source ∧
    eval x = extChartAt LowerModel a(p) z - extChartAt LowerModel a(p) a(p)
  eval_derivative : HasFDerivAt eval (fderiv ℝ eval 0) 0
  eval_onto : ∀ v : V, ∃ x : (σ hq).ker, S hq x = 0 ∧ fderiv ℝ eval 0 x = v

/-- Intersect only open neighbourhoods and restrict the true quotient
chart, retaining the very same tube. -/
theorem exists_roundTorusMovingHemisphereDiscEndpointNeighborhood (hq : 2 < q) (p : T) :
    Nonempty (RoundTorusMovingHemisphereDiscEndpointNeighborhood hq p) := by
  obtain ⟨U₀, core₀, hU₀, h00, hC₀, hD₀, hregion₀, hcore₀, htube⟩ :=
    exists_roundTorusMovingHemisphereDiscIndexedTube hq a(p)
  obtain ⟨Ue, eval, hUe, h0e, hy, he, heval, hEvalRank⟩ :=
    exists_roundTorusMovingHemisphereDiscIndexedLiftedEval hq p
  obtain ⟨Q₀, hq₀, hQ₀, hRead⟩ := exists_roundTorusMovingHemisphereDiscMarkedQuotient hq p
  let B₀ := U₀ ∩ Ue
  let C₀ := core₀ ∩ Ue
  have hBD : B₀ ⊆ closure C₀ := by
    intro x hx
    change x ∈ closure (core₀ ∩ Ue)
    rw [inter_comm core₀ Ue]
    exact hUe.inter_closure ⟨hx.2, hD₀ hx.1⟩
  have hC : C₀ ⊆ B₀ := inter_subset_inter hC₀ Subset.rfl
  let π := roundTorusMovingHemisphereDiscIndexedZeroProjection hq
  have hπ : IsInducing π := isInducing_roundTorusMovingHemisphereDiscIndexedZeroProjection hq
  have hC₀z : π (z₀ hq) ∈ C₀ := by
    change roundTorusMovingHemisphereDiscIndexedZeroProjection hq (z₀ hq) ∈ C₀
    rw [roundTorusMovingHemisphereDiscIndexedZeroProjection_origin]
    exact ⟨h00, h0e⟩
  obtain ⟨U₁, core₁, Q₁, hU₁, hUsub, hzC, hCsub, hC₁, hD₁, hQ₁S, hQ₁sub, hQ₁z, hQ₁⟩ :=
    exists_roundTorusMovingHemisphereDisc_refineMarkedSource π hπ Q₀ hq₀ (hU₀.inter hUe) hC₀z hC hBD
  have h0₁ : (0 : U) ∈ core₁ := by
    simpa only [π, roundTorusMovingHemisphereDiscIndexedZeroProjection_origin] using hzC
  have hU₁₀ : U₁ ⊆ U₀ := fun x hx ↦ (hUsub hx).1
  have hcore₁₀ : core₁ ⊆ core₀ := fun x hx ↦ (hCsub hx).1
  have hUa : U₁ ⊆ roundTorusMovingHemisphereDiscIndexedAmbientRegion hq :=
    fun x hx ↦ roundTorusMovingHemisphereDiscIndexedAmbientRegion_intro hq x (hregion₀ x (hU₁₀ hx))
  refine ⟨{
    source := U₁
    core := core₁
    open_source := hU₁
    zero_core := h0₁
    core_subset := hC₁
    core_dense := hD₁
    view_source := hUa
    view_core := fun x hx ↦ hcore₀ x (hcore₁₀ hx)
    tube := roundTorusMovingHemisphereDiscTupleTube_restrict htube hU₁₀ hcore₁₀
    quotient := Q₁
    quotient_source := hQ₁S
    quotient_target := ?_
    quotient_read := ?_
    eval := eval
    eval_center := hy
    eval_read := fun x hx ↦ he x (hUsub hx).2
    eval_derivative := heval
    eval_onto := hEvalRank }⟩
  · have hh := Q₁.map_source hQ₁z
    rw [hQ₁, hQ₀] at hh
    exact hh
  · intro x hx hz
    have H : (⟨x, hz⟩ : Z hq) ∈ Q₁.source := by
      refine (Set.ext_iff.1 hQ₁S _).2 ?_
      simpa only [mem_preimage, π, roundTorusMovingHemisphereDiscIndexedZeroProjection_apply] using hx
    obtain ⟨w, hw, hmap, hq⟩ := hRead ⟨x, hz⟩ (hQ₁sub H)
    exact ⟨w, hw, hmap, (hQ₁ _).trans hq⟩

end JainFirst.NativeInterface.V2
