module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Residual
public import JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing

/-!
# Agreement of the `H`-residual with the forced residual of `NativeBaseQuotientHamiltonianForcing`

The slice residual with the ambient Hamiltonian field `X` (`sliceResidualH`, package O1) is the forced slice residual
`forcedSliceResidual` of `JainFirst/Pairwise/NativeBaseQuotientHamiltonianForcing.lean` with the zeroth-order forcing
`B = −J X`, read pointwise as `B p = −(Jt p)(X p)` (`hamiltonianForcing`):

* `sliceResidualH_eq_forcedSliceResidual`: identity of the two residual families (no hypothesis);
* `ambientVariationH_eq_forcedAmbientVariation`: identity of the two first variations, for a `C²` family and `Jt`,
  `X` differentiable at the centre (both are the derivative at `0` of the same family).
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The zeroth-order forcing `B = −J X`, pointwise: `B p = −(Jt p)(X p)`. -/
def hamiltonianForcing (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W) : ℝ × W → W :=
  fun p ↦ -(Jt p (X p))

/-- **The `H`-residual is the forced residual with `B = −J X`.** -/
theorem sliceResidualH_eq_forcedSliceResidual (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W)
    (M : ℝ × Point → W) (w : Point) :
    sliceResidualH Jt X M w = forcedSliceResidual Jt (hamiltonianForcing Jt X) M w := by
  funext t
  simp only [sliceResidualH, forcedSliceResidual, sliceResidual, hamiltonianForcing, map_sub]
  abel

/-- **The two first variations agree** (`B = −J X`). -/
theorem ambientVariationH_eq_forcedAmbientVariation {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
    {M : ℝ × Point → W} {w : Point} (hM : ContDiffAt ℝ 2 M (0, w))
    (hJ : DifferentiableAt ℝ Jt (w.2, M (0, w))) (hX : DifferentiableAt ℝ X (w.2, M (0, w))) :
    ambientVariationH Jt X M w = forcedAmbientVariation Jt (hamiltonianForcing Jt X) M w := by
  have hB : DifferentiableAt ℝ (hamiltonianForcing Jt X) (w.2, M (0, w)) :=
    (hJ.clm_apply hX).neg
  have h₁ := hasDerivAt_sliceResidualH hM hJ hX
  rw [sliceResidualH_eq_forcedSliceResidual] at h₁
  exact h₁.unique (hasDerivAt_forcedSliceResidual hM hJ hB)

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
