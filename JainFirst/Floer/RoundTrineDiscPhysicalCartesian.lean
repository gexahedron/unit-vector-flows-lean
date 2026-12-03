module

public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
import all JainFirst.Floer.MinimalDiscTrineRotatedCoordinates

/-!
# Physical Cartesian residual in the actual transported affine chart

For every smooth physical disc map in the chart, not only its solutions,
the chart differential sends the true manifold CR residual to the two
classical within-derivative slots with their exact Cartesian signs.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2400000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The actual smooth-map Cauchy–Riemann section has the stated ordinary
Cartesian readout at every interior point of the closed-disc chart. -/
theorem roundTrineDiscPhysicalCartesianInChart (i : Fin 3) (g : TriangleRotationGroup)
    (u : ℂ → TrineProduct) (hu : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ u closedDisc)
    (z : ℂ) (hz : z ∈ openDisc) (hc : u z ∈ (trineRotatedAffineChart i g).source) :
    let ψ := trineRotatedAffineChart i g
    let D := mfderivWithin 𝓘(ℝ, ℂ) triangleModel u closedDisc z
    let Dx := D ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm 1)
    let Dy := D ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm I)
    mfderiv triangleModel 𝓘(ℝ, V) ψ (u z) (Dy - triangleProductStructure (u z) Dx) =
      fderivWithin ℝ (ψ ∘ u) closedDisc z I - I • fderivWithin ℝ (ψ ∘ u) closedDisc z 1 := by
  let ψ := trineRotatedAffineChart i g
  have hN : closedDisc ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hu' : MDifferentiableAt 𝓘(ℝ, ℂ) triangleModel u z :=
    ((hu z (ball_subset_closedBall hz)).contMDiffAt hN).mdifferentiableAt (by simp)
  have hc' := ψ.mdifferentiableAt (by simp) hc
  let A := mvfderiv triangleModel ψ (u z)
  let D := mfderiv 𝓘(ℝ, ℂ) triangleModel u z
  let ℓ := tangentSpaceCastModel 𝓘(ℝ, ℂ) z
  have hF (a : ℂ) : fderivWithin ℝ (ψ ∘ u) closedDisc z a = A (D (ℓ.symm a)) := by
    have H := mvfderiv_comp_apply z hc' hu' (ℓ.symm a)
    rw [mvfderiv_eq_fderiv] at H
    change fderiv ℝ (ψ ∘ u) z (ℓ (ℓ.symm a)) = A (D (ℓ.symm a)) at H
    rw [ℓ.apply_symm_apply] at H
    rwa [fderivWithin_of_mem_nhds hN]
  have hJ (v : TangentSpace triangleModel (u z)) :
      A (triangleProductStructure (u z) v) = I • A v := by
    have h := (trineRotatedAffineChart_pseudoholomorphicAt i g hc).mfderiv_apply_commute v
    exact h.trans (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := V) (ψ (u z)) (A v))
  dsimp only
  rw [mfderivWithin_of_mem_nhds hN, hF I, hF 1]
  change A (D (ℓ.symm I) - triangleProductStructure (u z) (D (ℓ.symm 1))) =
    A (D (ℓ.symm I)) - I • A (D (ℓ.symm 1))
  exact (A.map_sub _ _).trans (congrArg (fun x ↦ A (D (ℓ.symm I)) - x) (hJ (D (ℓ.symm 1))))

end JainFirst.PaperFaithful.Pearl2
