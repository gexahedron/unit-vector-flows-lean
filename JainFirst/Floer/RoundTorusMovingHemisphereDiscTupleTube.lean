module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleRaw
public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.NativeInterface.V2.Tube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleRaw

/-! Realize the actual new native tube. The smooth injected finite fibres
and their represented closed-source values are literally conjugated. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.TrineReindex
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 125000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "X" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => triangleModel
local notation "φ" => coordinateDiffeomorph
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Eπ" => (Fin 3 → F)
local notation "E₃" => (F × (F × F))
local notation "D" => (Fin 0 → ℝ)
local notation "R" => roundTorusMovingHemisphereDiscTupleLinear
private abbrev e : Eπ ≃L[ℝ] E₃ := (R).toContinuousLinearEquiv
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "P₃" => roundTorusMovingHemisphereDiscTuplePlanes
local notation "S" => roundTorusMovingHemisphereDiscTupleDomain (q := q)
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

/-- The exact pullback neighbourhood and literal nested map form a genuine
native tube, with the same radius and actual closed-disc value readout. -/
theorem roundTorusMovingHemisphereDiscTuple_tube (P : ℂ → Submodule ℝ Eπ)
    {U core : Set W(P)} {map : W(P) → ℂ → X}
    (h : TubularChartRealization (I := Iπ) closedDisc μ (q : ℝ≥0∞) jet
      (ContinuousLinearMap.id ℝ W(P)) W(P).subtypeL (fun _ ↦ (0 : D)) U core map) :
    TubularChartRealization (I := I₃) closedDisc μ (q : ℝ≥0∞) jet
      (ContinuousLinearMap.id ℝ W(P₃ P)) W(P₃ P).subtypeL (fun _ ↦ (0 : D))
      ((S P).symm ⁻¹' U) ((S P).symm ⁻¹' core) (fun x z ↦ φ (map ((S P).symm x) z)) := by
  obtain ⟨value, tube, r, hr, hR, hC, hS, hM, hJ⟩ := h
  let g : D × ℂ × E₃ → D × ℂ × Eπ := fun a ↦ (a.1, a.2.1, (R).symm a.2.2)
  let value' : W(P₃ P) →L[ℝ] C(closedDisc, E₃) :=
    ((e).toContinuousLinearMap.compLeftContinuous ℝ closedDisc).comp
      (value.comp (S P).symm.toContinuousLinearMap)
  refine ⟨value', φ ∘ tube ∘ g, r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ x hξ hx z
    have H := hR (((R).symm : E₃ → Eπ) ∘ ξ) ((S P).symm x)
      ((e).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ)
      (roundTorusMovingHemisphereDiscTuple_represented_symm P x hξ hx) z
    change R (value ((S P).symm x) z) = ξ z
    rw [H]
    exact (R).apply_symm_apply _
  · intro x hx
    obtain ⟨ξ, hξ, hraw⟩ := hC ((S P).symm x) hx
    change (((S P).symm x).val : ℂ → Eπ × Eπ × Eπ) =ᵐ[μ] jet ξ at hraw
    refine ⟨(R : Eπ → E₃) ∘ ξ, (e).toContinuousLinearMap.contDiff.comp_contDiffOn hξ, ?_⟩
    have he := roundTorusMovingHemisphereDiscTuple_represented P ((S P).symm x) hξ hraw
    rwa [(S P).apply_symm_apply] at he
  · have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((e).symm.toContinuousLinearMap.contDiff.comp (contDiff_snd.comp contDiff_snd)))
    apply (φ).contMDiff.comp_contMDiffOn (hS.comp hg.contMDiff.contMDiffOn ?_)
    rintro a ⟨⟨x, hx, hp⟩, hz, hv⟩
    exact ⟨⟨(S P).symm x, hx, hp⟩, hz, by simpa only [g, LinearIsometryEquiv.norm_map] using hv⟩
  · intro x hx z
    obtain ⟨hNorm, hVal⟩ := hM ((S P).symm x) hx z
    have he : value' x z = R (value ((S P).symm x) z) := rfl
    constructor
    · rw [show (ContinuousLinearMap.id ℝ W(P₃ P)) x = x from rfl, he, LinearIsometryEquiv.norm_map]
      exact hNorm
    · change φ (map ((S P).symm x) z) = φ (tube (0, z, (R).symm (value' x z)))
      rw [he, LinearIsometryEquiv.symm_apply_apply]
      exact congrArg φ hVal
  · intro x hx z hz a ha b hb he
    apply (R).symm.injective
    apply hJ ((S P).symm x) hx z hz
    · simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using ha
    · simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hb
    · exact (φ).injective he

end JainFirst.NativeInterface.V2
