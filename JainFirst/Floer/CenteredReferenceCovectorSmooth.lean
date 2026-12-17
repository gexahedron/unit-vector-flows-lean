module

public import JainFirst.Floer.CalibratedBlockHamiltonians
import all JainFirst.Floer.CalibratedBlockHamiltonians
import all JainFirst.Floer.AffineNeckHamiltonian

/-! The moving real center of a calibrated neck gives an actual smooth covector model. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {m : ℕ}

theorem centeredReferenceCovector_smooth (D : StripData form) (d : PolygonDomain m) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : ℝ × ℂ × M ↦ centeredReferenceCovector D.hamiltonian d p.1 p.2.1 p.2.2 v)
      {p | p.2.1 ∈ d.surface ∧ outputHalfPlaneCoordinate d p.2.1 ≠ (p.1 : ℂ)} := by
  let S : Set (ℝ × ℂ × M) := {p | p.2.1 ∈ d.surface ∧ outputHalfPlaneCoordinate d p.2.1 ≠ (p.1 : ℂ)}
  let T : Set (ℝ × ℂ) := {p | p.2 ∈ d.surface ∧ outputHalfPlaneCoordinate d p.2 ≠ (p.1 : ℂ)}
  let Q := 𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℂ).prod I)
  let project (p : ℝ × ℂ × M) := (p.1,p.2.1)
  have hProject : ContMDiff Q 𝓘(ℝ,ℝ × ℂ) ∞ project :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hMap : MapsTo project S T := fun _ hp ↦ hp
  have hTime : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ centeredReferenceTime d p.1 p.2) T := by
    intro p hp
    exact (centeredReferenceTime_joint_contDiffAt d p.1 hp.1 hp.2).contDiffWithinAt
  have hDTime : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ fderiv ℝ (centeredReferenceTime d p.1) p.2 v) T := by
    intro p hp
    exact (centeredReferenceTime_sourceDiff_contDiffAt d p.1 hp.1 hp.2 v).contDiffWithinAt
  have hRead : ContMDiffOn Q (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × ℂ × M ↦ (centeredReferenceTime d p.1 p.2.1,p.2.2)) S :=
    (hTime.contMDiffOn.comp hProject.contMDiffOn hMap).prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn
  apply ((D.hamiltonian.contMDiff.comp_contMDiffOn hRead).mul
    (hDTime.contMDiffOn.comp hProject.contMDiffOn hMap)).congr
  intro p _
  rfl

theorem centeredReferenceCovector_finiteCoordinate (D : StripData form) (d : PolygonDomain m)
    (i : Fin m) (z : ℂ) (x : M) :
    centeredReferenceCovector D.hamiltonian d (finiteCoordinate d i) z x =
      affineNeckCovector D.hamiltonian d i z x := by
  have hTime : centeredReferenceTime d (finiteCoordinate d i) = affineNeckTime d i := by
    funext w
    rw [centeredReferenceTime_coordinate,affineNeckTime_coordinate]
  simp only [centeredReferenceCovector,affineNeckCovector,hTime]

end JainFirst.NativeInterface.V2.MarkedAffineSplice
