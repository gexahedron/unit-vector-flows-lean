module

public import JainFirst.Floer.MovingHamiltonianGaugeTransport
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.V4.Coherence

/-! Literal V4 Hamiltonian convergence from the actual sewn patch and the same selected geometry. -/

public noncomputable section

open Complex Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {q b n m : ℕ}
  (D : FloerGeometry (form := form) L) (C : SewingPatch O q b (n + 1) (m + 1))

local notation "B" => SewingParameters q b
local notation "Q" => (fun p : B ↦ D.polygonData (m + 1) C.componentLabels (C.componentDomain p))
local notation "Src" => Subtype (fun p : B × ℂ ↦
  Prod.snd p ∈ PolygonDomain.surface (SewingPatch.componentDomain C (Prod.fst p)))

/-- Exact equality of the selected forms on the literal retained regions
gives the actual V4 Hamiltonian jet limit, even in a different observed gauge. -/
theorem componentHamiltonian_tendsto_of_movingSewingPatch (hm : 1 ≤ m)
    (hAngle : Continuous (fun p ↦ (C.componentDomain p).angle))
    (hRegion : IsOpen {p : Src | p.val ∈ C.region})
    (p₀ : B) (hRetains : ∀ z ∈ (C.componentDomain p₀).surface, (p₀,z) ∈ C.region)
    (ps : ℕ → B) (hps : Tendsto ps atTop (𝓝 p₀))
    (hQ : ∀ w, ContMDiffOn (𝓘(ℝ,B).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ ((Q) p.1).hamiltonianForm p.2.1 p.2.2 w)
      {p | p.2.1 ∈ (C.componentDomain p.1).surface})
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hψ : ComponentLimit C.parentLabels C.componentLabels (C.parentDomain ∘ ps) (C.componentDomain p₀) ψ π)
    (hφ : ComponentLimit C.parentLabels C.componentLabels (C.parentDomain ∘ ps) (C.componentDomain p₀) φ π)
    (hEmbed : ∀ k, EqOn (C.embed (ps k)) (ψ k).toFun {z | (ps k,z) ∈ C.region})
    (hPull : ∀ k z, (ps k,z) ∈ C.region → ∀ x w,
      (D.polygonData (n + 1) C.parentLabels (C.parentDomain (ps k))).hamiltonianForm (C.embed (ps k) z) x
        (fderivWithin ℝ (C.embed (ps k)) (C.componentDomain (ps k)).surface z w) =
          ((Q) (ps k)).hamiltonianForm z x w)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ (C.componentDomain p₀).surface ×ˢ (extChartAt I x₀).target) (r : ℕ) (v : ℂ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (fun p : ℂ × E ↦ componentHamiltonian D C.parentLabels (C.parentDomain (ps k)) (φ k) v p.1
        ((extChartAt I x₀).symm p.2))
      ((C.componentDomain p₀).surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r
        (fun p : ℂ × E ↦ componentHamiltonian D C.componentLabels (C.componentDomain p₀) DiscAutomorphism.refl v p.1
          ((extChartAt I x₀).symm p.2))
        ((C.componentDomain p₀).surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  apply componentHamiltonian_tendsto_of_moving_compact_agreement hm D C.parentLabels C.componentLabels
    (C.parentDomain ∘ ps) C.componentDomain p₀ hAngle ps hps (Q) hQ (fun _ _ _ _ ↦ rfl)
    ψ φ π hψ hφ _ x₀ K hK hKS r v
  intro F hF hFS
  have hMove := PolygonDomain.eventually_compact_subset_movingSurface C.componentDomain hAngle p₀ hF hFS
  have hCut := C.eventually_compact_subset_region hAngle hRegion p₀ hF hFS (fun z hz ↦ hRetains z (hFS hz))
  filter_upwards [hps.eventually hMove,hps.eventually hCut] with k hS hR z hz x w
  have hzR := hR z hz
  have hDerivative := C.embed_fderivWithin_eq_of_gauge hRegion (ps k) (hS hz) hzR (ψ k) (hEmbed k)
  have h := hPull k z hzR x w
  rw [hEmbed k hzR,hDerivative,PolygonData.hamiltonianForm_apply] at h
  simpa only [componentHamiltonian,Function.comp_def] using h

end JainFirst.Floer.V4
