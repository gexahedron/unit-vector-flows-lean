module

public import JainFirst.NativeInterface.PolygonTransportedWeakCR
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! The actual nonzero first source direction has a smooth inverse factor
for any compatible Cauchy–Riemann principal coefficient. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

theorem contDiffOn_polygonPhysicalWeakRHS {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set (ℂ × V)} {a : ℂ → ℂ}
    {J : ℂ → V → V →L[ℝ] V} {R : ℂ → V → V}
    (ha : ContDiffOn ℝ ∞ (a ∘ Prod.fst) U) (hJ : ContDiffOn ℝ ∞ (uncurry J) U)
    (hR : ContDiffOn ℝ ∞ (uncurry R) U)
    (ha₀ : ∀ q ∈ U, a q.1 ≠ 0) (hJ₂ : ∀ q ∈ U, J q.1 q.2 * J q.1 q.2 = -1) :
    ContDiffOn ℝ ∞ (fun q : ℂ × V ↦ -((polygonPhysicalCRFactor (a q.1) (J q.1 q.2)).inverse (R q.1 q.2))) U := by
  let C (q : ℂ × V) := polygonPhysicalCRFactor (a q.1) (J q.1 q.2)
  have hC : ContDiffOn ℝ ∞ C U := contDiff_polygonPhysicalCRFactor.comp_contDiffOn (ha.prodMk hJ)
  have hCi (q : ℂ × V) (hq : q ∈ U) : (C q).IsInvertible :=
    polygonPhysicalCRFactor_isInvertible (ha₀ q hq) (hJ₂ q hq)
  exact ((hC.clm_inverse hCi).clm_apply hR).neg

end JainFirst.NativeInterface
