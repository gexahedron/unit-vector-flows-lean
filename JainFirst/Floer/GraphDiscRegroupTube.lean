module

public import JainFirst.Floer.RoundDiscRawLinearCoordinates
public import JainFirst.NativeInterface.V2.Tube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Tube

/-!
# Regroup the literal graph-disc completion and nonlinear tube

A finite-coordinate regrouping acts on all three original raw jet slots.
The completed map chart, its dense core, and its finite-radius tube are
transported by that same isometry and the actual ambient diffeomorphism.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 130000

variable {E F H H' M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F H'}
  [MetricSpace M] [ChartedSpace H M]
  [MetricSpace N] [ChartedSpace H' N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "D" => (Fin 0 → ℝ)
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The boundary planes in the original order of the graph tangent model. -/
def graphDiscRegroupPlanes (R : E ≃ₗᵢ[ℝ] F) (P : ℂ → Submodule ℝ F) (z : ℂ) :
    Submodule ℝ E := (P z).comap R.toLinearEquiv.toLinearMap

/-- The actual completed source equivalence, induced by regrouping all
three raw jet slots in the native norm. -/
def graphDiscRegroupDomain (R : E ≃ₗᵢ[ℝ] F) (P : ℂ → Submodule ℝ F) :
    W(graphDiscRegroupPlanes R P) ≃L[ℝ] W(P) :=
  realCompactDiscJetEquiv R.toContinuousLinearEquiv (fun _ _ _ ↦ Iff.rfl)

/-- Literal regrouping carries the finite-radius tube to the original
ambient manifold and the original completed raw source. -/
theorem graphDiscRegroup_tube (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (P : ℂ → Submodule ℝ F) {U core : Set W(P)} {m : W(P) → ℂ → N}
    (h : TubularChartRealization (I := I') closedDisc μ p jet
      (ContinuousLinearMap.id ℝ W(P)) W(P).subtypeL (fun _ ↦ (0 : D)) U core m) :
    let G := graphDiscRegroupDomain (p := p) R P
    TubularChartRealization (I := I) closedDisc μ p jet
      (ContinuousLinearMap.id ℝ W(graphDiscRegroupPlanes R P))
      W(graphDiscRegroupPlanes R P).subtypeL (fun _ ↦ (0 : D))
      (G ⁻¹' U) (G ⁻¹' core) (fun x z ↦ φ.symm (m (G x) z)) := by
  let G := graphDiscRegroupDomain (p := p) R P
  let e := R.toContinuousLinearEquiv
  obtain ⟨value, tube, r, hr, hR, hC, hS, hM, hJ⟩ := h
  let value' : W(graphDiscRegroupPlanes R P) →L[ℝ] C(closedDisc, E) :=
    (e.symm.toContinuousLinearMap.compLeftContinuous ℝ closedDisc).comp
      (value.comp G.toContinuousLinearMap)
  let g : D × ℂ × E → D × ℂ × F := fun a ↦ (a.1, a.2.1, R a.2.2)
  refine ⟨value', φ.symm ∘ tube ∘ g, r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ x hξ hx z
    have hrep := compactDiscRawSlotMapLp_represented e.toContinuousLinearMap x.val hξ hx
    have hv : (G x).val = compactDiscRawSlotMapLp e.toContinuousLinearMap x.val := rfl
    rw [← hv] at hrep
    have H := hR (e ∘ ξ) (G x) (e.toContinuousLinearMap.contDiff.comp_contDiffOn hξ) hrep z
    change e.symm (value (G x) z) = ξ z
    rw [H, Function.comp_apply, e.symm_apply_apply]
  · intro x hx
    obtain ⟨ξ, hξ, hraw⟩ := hC (G x) hx
    have hrep := compactDiscRawSlotMapLp_represented e.symm.toContinuousLinearMap (G x).val hξ hraw
    have hv : (G x).val = compactDiscRawSlotMapLp e.toContinuousLinearMap x.val := rfl
    rw [hv, compactDiscRawSlotMapLp_symm_left] at hrep
    exact ⟨e.symm ∘ ξ, e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ, hrep⟩
  · have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk
      (contDiff_snd.fst.prodMk (e.toContinuousLinearMap.contDiff.comp contDiff_snd.snd))
    apply φ.symm.contMDiff.comp_contMDiffOn (hS.comp hg.contMDiff.contMDiffOn ?_)
    rintro a ⟨⟨x, hx, hp⟩, hz, hv⟩
    exact ⟨⟨G x, hx, hp⟩, hz, by simpa only [g, R.norm_map] using hv⟩
  · intro x hx z
    obtain ⟨hNorm, hVal⟩ := hM (G x) hx z
    have he : value' x z = R.symm (value (G x) z) := rfl
    constructor
    · rw [show (ContinuousLinearMap.id ℝ W(graphDiscRegroupPlanes R P)) x = x from rfl,
        he, R.symm.norm_map]
      exact hNorm
    · change φ.symm (m (G x) z) = φ.symm (tube (0, z, R (value' x z)))
      rw [he, R.apply_symm_apply]
      exact congrArg φ.symm hVal
  · intro x hx z hz a ha b hb he
    apply R.injective
    apply hJ (G x) hx z hz
    · simpa only [Metric.mem_ball, dist_zero_right, R.norm_map] using ha
    · simpa only [Metric.mem_ball, dist_zero_right, R.norm_map] using hb
    · exact φ.symm.injective he

/-- The same regrouping preserves the open neighbourhood, zero, and
dense smooth core; these are the sets used by the transported tube. -/
theorem graphDiscRegroup_neighbourhood (R : E ≃ₗᵢ[ℝ] F) (P : ℂ → Submodule ℝ F)
    {U core : Set W(P)} (hU : IsOpen U) (h0 : 0 ∈ core)
    (hc : core ⊆ U) (hd : U ⊆ closure core) :
    let G := graphDiscRegroupDomain (p := p) R P
    IsOpen (G ⁻¹' U) ∧ 0 ∈ G ⁻¹' core ∧ G ⁻¹' core ⊆ G ⁻¹' U ∧
      G ⁻¹' U ⊆ closure (G ⁻¹' core) := by
  let G := graphDiscRegroupDomain (p := p) R P
  refine ⟨hU.preimage G.continuous, ?_, preimage_mono hc, ?_⟩
  · change G 0 ∈ core
    simpa only [G.map_zero] using h0
  · intro x hx
    change x ∈ closure (G.toHomeomorph ⁻¹' core)
    rw [← G.toHomeomorph.preimage_closure]
    exact hd hx

/-- The represented smooth core of a literal native tube consists of
actual smooth maps, by its joint tube and exact pointwise readout. -/
theorem graphDiscTube_core_smooth (P : ℂ → Submodule ℝ E)
    {U core : Set W(P)} {m : W(P) → ℂ → M} (hc : core ⊆ U)
    (h : TubularChartRealization (I := I) closedDisc μ p jet
      (ContinuousLinearMap.id ℝ W(P)) W(P).subtypeL (fun _ ↦ (0 : D)) U core m) :
    ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (m x) closedDisc := by
  obtain ⟨value, tube, r, _, hRead, hCore, hSmooth, hMap, _⟩ := h
  intro x hx
  obtain ⟨ξ, hξ, hraw⟩ := hCore x hx
  have hread (z : closedDisc) : value x z = ξ z := hRead ξ x hξ hraw z
  have hC : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (fun z ↦ tube (0, z, ξ z)) closedDisc := by
    apply hSmooth.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk hξ)).contMDiffOn
    intro z hz
    refine ⟨⟨x, hc hx, rfl⟩, hz, ?_⟩
    change ‖ξ z‖ < r
    rw [← hread ⟨z, hz⟩]
    exact (hMap x (hc hx) ⟨z, hz⟩).1
  exact hC.congr fun z hz ↦ (hMap x (hc hx) ⟨z, hz⟩).2.trans
    (congrArg (fun v ↦ tube (0, z, v)) (hread ⟨z, hz⟩))

end JainFirst.NativeInterface.V2
