module

public import JainFirst.Floer.StableEndPerturbations
public import JainFirst.Floer.StableEndHamiltonianSmooth
public import JainFirst.Floer.StableStripSmooth
import all JainFirst.Floer.StableEndPerturbations

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.StableEndHamiltonians

open StableStrip

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n m : ℕ}

/-- The concrete stable polygon data are jointly smooth in all marked angles. -/
theorem stablePolygonData_family_smooth {d : (Fin m → ℝ) → PolygonDomain n}
    (P : Fin (n + 1) → StripData form) (J : SmoothAlmostComplexStructure I M)
    (hJ : form.Compatible J) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    let S : Set ((Fin m → ℝ) × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (stablePolygonData (d p.1) P J hJ).hamiltonianReal p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (stablePolygonData (d p.1) P J hJ).hamiltonianImag p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        (((stablePolygonData (d p.1) P J hJ).complexStructure p.2.1).toEndomorphism p.2.2)) S ∧
    ∀ i : Fin (n + 1), ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((stablePolygonData (d p.1) P J hJ).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  unfold stablePolygonData
  refine polygonData_family_smooth (fun a ↦ stableRadialEnds (d a)) P J hJ hU hd ?_ ?_
  · exact stableEndRadius_contDiffOn hd
  · intro i
    exact stableEndChart_contDiffOn hd i

end JainFirst.Floer.StableEndHamiltonians
