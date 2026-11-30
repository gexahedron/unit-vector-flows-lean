module

public import JainFirst.Floer.V3.Coherence
public import JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.V3.Coherence
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Smooth Hamiltonian covectors inherited from the already selected domain family. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V3

variable {E H M O A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {D : FloerGeometry (form := form) L}

/-- The two actual smooth coefficients give a smooth family of evaluations
of the selected covector; this applies to each moving component body. -/
theorem SmoothDomainDependence.hamiltonianForm_contMDiffOn (hD : SmoothDomainDependence D)
    {b n : ℕ} (X : Fin (n + 2) → O) (d : (Fin b → ℝ) → PolygonDomain (n + 1))
    (U : Set (Fin b → ℝ)) (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ, Fin b → ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : (Fin b → ℝ) × ℂ × M ↦ (D.polygonData (n + 1) X (d p.1)).hamiltonianForm p.2.1 p.2.2 w)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
  obtain ⟨hR,hI,_,_⟩ := hD b n X d U hU hd
  refine (((contMDiffOn_const (c := w.re)).mul hR).add
    ((contMDiffOn_const (c := w.im)).mul hI)).congr ?_
  intro p _
  rw [PolygonData.hamiltonianForm_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]

/-- Adjoining independent sewing parameters preserves the genuine body-field
smoothness used to assemble the normalized moving Hamiltonian. -/
theorem SmoothDomainDependence.hamiltonianForm_withParameters (hD : SmoothDomainDependence D)
    {b n : ℕ} (X : Fin (n + 2) → O) (d : (Fin b → ℝ) → PolygonDomain (n + 1))
    (hd : ContDiff ℝ ∞ (fun a ↦ (d a).angle)) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ, A × (Fin b → ℝ)).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : (A × (Fin b → ℝ)) × ℂ × M ↦
        (D.polygonData (n + 1) X (d p.1.2)).hamiltonianForm p.2.1 p.2.2 w)
      {p | p.2.1 ∈ (d p.1.2).surface} := by
  let f (p : (A × (Fin b → ℝ)) × ℂ × M) : (Fin b → ℝ) × ℂ × M := (p.1.2,p.2)
  have hProj : ContMDiff 𝓘(ℝ, A × (Fin b → ℝ)) 𝓘(ℝ, Fin b → ℝ) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  have hF : ContMDiff (𝓘(ℝ, A × (Fin b → ℝ)).prod (𝓘(ℝ,ℂ).prod I))
      (𝓘(ℝ, Fin b → ℝ).prod (𝓘(ℝ,ℂ).prod I)) ∞ f :=
    (hProj.comp contMDiff_fst).prodMk contMDiff_snd
  exact (hD.hamiltonianForm_contMDiffOn X d univ isOpen_univ hd.contDiffOn w).comp
    hF.contMDiffOn (fun _ hp ↦ ⟨mem_univ _,hp⟩)

end JainFirst.Floer.V3
