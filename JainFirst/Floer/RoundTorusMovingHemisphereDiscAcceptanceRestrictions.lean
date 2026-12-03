module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
import all JainFirst.NativeInterface.V2.Tube

/-! Restrict a genuine lower Clifford tube and its marked chart without
altering their maps. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000

/-- An induced zero-domain topology makes the exact chart source the part of
that same zero domain over one open raw-state region. Restrict its original
dense smooth core by the same open set. -/
theorem exists_roundTorusMovingHemisphereDisc_refineMarkedSource {W Z Y : Type}
    [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Y]
    (π : Z → W) (hπ : IsInducing π) (C : OpenPartialHomeomorph Z Y)
    {z₀ : Z} (hz₀ : z₀ ∈ C.source) {U core : Set W}
    (hU : IsOpen U) (hc₀ : π z₀ ∈ core) (hcU : core ⊆ U) (hd : U ⊆ closure core) :
    ∃ (U' core' : Set W) (Q : OpenPartialHomeomorph Z Y),
      IsOpen U' ∧ U' ⊆ U ∧ π z₀ ∈ core' ∧ core' ⊆ core ∧ core' ⊆ U' ∧ U' ⊆ closure core' ∧
      Q.source = π ⁻¹' U' ∧ Q.source ⊆ C.source ∧ z₀ ∈ Q.source ∧ ∀ x, Q x = C x := by
  obtain ⟨O, hO, hOC⟩ := hπ.isOpen_iff.1 C.open_source
  have hzO : π z₀ ∈ O := (Set.ext_iff.1 hOC z₀).2 hz₀
  let Q := C.restr (π ⁻¹' U)
  have hS : Q.source = C.source ∩ π ⁻¹' U := C.restr_source' _ (hU.preimage hπ.continuous)
  refine ⟨O ∩ U, O ∩ core, Q, hO.inter hU, inter_subset_right,
    ⟨hzO, hc₀⟩, inter_subset_right, fun _ h ↦ ⟨h.1, hcU h.2⟩,
    fun _ h ↦ hO.inter_closure ⟨h.1, hd h.2⟩, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · rw [hS, ← hOC]
    rfl
  · rw [hS]
    exact inter_subset_left
  · exact (Set.ext_iff.1 hS z₀).2 ⟨hz₀, hcU hc₀⟩


variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "planes" => roundTorusMovingHemisphereDiscIndexedPlanes

/-- The literal original indexed physical tube predicate. -/
abbrev RoundTorusMovingHemisphereDiscEndpointTube (U₀ C₀ : Set U)
    (m₀ : U → ℂ → Fin 3 → UnitSphere) :=
  TubularChartRealization (I := Iπ) K μ (q : ℝ≥0∞) jet (ContinuousLinearMap.id ℝ U)
    (Submodule.subtypeL (RealCompactDiscW1p (p := (q : ℝ≥0∞)) planes))
    (fun _ ↦ (0 : Fin 0 → ℝ)) U₀ C₀ m₀

theorem roundTorusMovingHemisphereDiscTupleTube_restrict {U₀ C₀ U₁ C₁ : Set U}
    {m : U → ℂ → Fin 3 → UnitSphere} (h : RoundTorusMovingHemisphereDiscEndpointTube U₀ C₀ m) (hU : U₁ ⊆ U₀) (hC : C₁ ⊆ C₀) :
    RoundTorusMovingHemisphereDiscEndpointTube U₁ C₁ m := by
  obtain ⟨v, t, r, hr, hrepr, hsmooth, hcont, hmap, hinj⟩ := h
  exact ⟨v, t, r, hr, hrepr, fun x hx ↦ hsmooth x (hC hx),
    hcont.mono (by rintro w ⟨⟨x, hx, hw⟩, hz, hv⟩; exact ⟨⟨x, hU hx, hw⟩, hz, hv⟩),
    fun x hx ↦ hmap x (hU hx), fun x hx ↦ hinj x (hU hx)⟩

/-- The ambient tube region is exactly the three component native regions. -/
theorem roundTorusMovingHemisphereDiscIndexedAmbientRegion_intro (hq : 2 < q) (x : U)
    (hx : (G x).1 ∈ roundTorusMovingHemisphereDiscNativeRegion hq ∧
      (G x).2.1 ∈ roundDiscEquatorNativeRegion hq ∧ (G x).2.2 ∈ roundDiscEquatorNativeRegion hq) :
    x ∈ roundTorusMovingHemisphereDiscIndexedAmbientRegion hq := by
  unfold roundTorusMovingHemisphereDiscIndexedAmbientRegion
  exact hx

end JainFirst.NativeInterface.V2
