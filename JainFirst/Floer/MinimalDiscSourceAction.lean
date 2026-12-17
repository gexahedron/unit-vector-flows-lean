module

public import JainFirst.Floer.MinimalDiscAutomorphismRealization
public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-! Native holomorphic discs are preserved by the genuine smooth source action.
The existing action also preserves their full oriented relative class. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {u : Disc I L} {J : SmoothAlmostComplexStructure I M}

/-- The native Cauchy–Riemann equation implies complex linearity on every
source tangent vector, not only the two coordinate directions. -/
theorem Disc.IsHolomorphic.mfderiv_mul_I (hu : u.IsHolomorphic J)
    {z : ℂ} (hz : z ∈ openDisc) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I * w) =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z w) := by
  rw [mul_comm Complex.I w]
  exact (mfderiv 𝓘(ℝ, ℂ) I u z).toLinearMap.apply_mul_I_eq_of_apply_I_eq
    (A := (J.toEndomorphism (u z)).toLinearMap) (hu z hz) (J.apply_apply (u z)) w

/-- Reparametrization by the actual smooth source automorphism preserves the
native pseudoholomorphic equation. -/
theorem Disc.IsHolomorphic.reparametrize (hu : u.IsHolomorphic J)
    (f : DiscAutomorphism) : (u.reparametrize f).IsHolomorphic J := by
  intro z hz
  have hfd := (f.holomorphic z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hfd' := hfd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hfu := f.interior hz
  have hclosed : closedDisc ∈ 𝓝 (f.toFun z) :=
    mem_of_superset (isOpen_ball.mem_nhds hfu) ball_subset_closedBall
  have hud := (u.smooth (f.toFun z) (ball_subset_closedBall hfu)).contMDiffAt hclosed
  have hcomp := mfderiv_comp z (hud.mdifferentiableAt (by simp))
    (hfd.restrictScalars ℝ).mdifferentiableAt
  have hmul (q : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.toFun z q = deriv f.toFun z * q := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f.toFun z q = _
    rw [hfd'.fderiv]
    exact mul_comm _ _
  simp only [Disc.reparametrize]
  rw [hcomp]
  change mfderiv 𝓘(ℝ, ℂ) I u (f.toFun z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.toFun z Complex.I) =
    J (u (f.toFun z)) (mfderiv 𝓘(ℝ, ℂ) I u (f.toFun z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.toFun z (1 : ℂ)))
  rw [hmul Complex.I, hmul 1, mul_one, mul_comm (deriv f.toFun z) Complex.I]
  exact hu.mfderiv_mul_I hfu _

end JainFirst.Floer
