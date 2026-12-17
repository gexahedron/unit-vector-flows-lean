module

public import JainFirst.Native.NativeKleinCayleyFields
public import JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeRelativeHilbertDerivative

/-!
# The derivative of the symmetric Hilbert family

The four native pullbacks define one continuous linear coefficient map on
the original Hilbert parameter space. Differentiating the actual Cayley
formula retains the same coefficient map and radial reparametrization at
every parameter, including nonzero base coefficients.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "End" => E →L[ℝ] E
local notation "Time" => ℝ × M
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Λ" => HilbertParameters

/-- Evaluation of the existing native coefficient is bounded linear in its
Hilbert parameter. The ambient cutoff and native projection are retained. -/
def nativeRelativeHilbertCoefficientCLM
    (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (i : M → A) (normalize : A → M)
    (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (q : Time) : Λ →L[ℝ] End :=
  (nativeCompatibleDirectionCLM σ J q.2).comp
    ((spatialRestrictEndomorphismCLM (I := I) i normalize q.2).comp
      (χ (q.1, i q.2) • ((BoundedContinuousFunction.evalCLM ℝ (q.1, i q.2)).comp
        ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ).comp
          (smoothAmbientHilbertMap K)))))

theorem nativeRelativeHilbertCoefficientCLM_apply
    (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (i : M → A) (normalize : A → M)
    (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (q : Time) (b : Λ) :
    nativeRelativeHilbertCoefficientCLM σ J i normalize K χ q b =
      nativeRelativeHilbertCoefficient σ J i normalize K χ b q := by
  unfold nativeRelativeHilbertCoefficientCLM nativeRelativeHilbertCoefficient
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  rfl

section Pullback

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Differential pullback acts continuously and linearly on a parameterized
native coefficient, with both derivatives evaluated at the actual point. -/
def nativeEndPullbackParameterCLM (g : M ≃ₘ⟮I, I⟯ M)
    (C : Time → P →L[ℝ] End) (q : Time) : P →L[ℝ] End :=
  ((ContinuousLinearMap.compL ℝ E E E (mfderiv I I g q.2).inverse).comp
    (ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ E E E)
      (mfderiv I I g q.2))).comp (C (q.1, g q.2))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem nativeEndPullbackParameterCLM_apply (g : M ≃ₘ⟮I, I⟯ M)
    (C : Time → P →L[ℝ] End) (q : Time) (b : P) :
    nativeEndPullbackParameterCLM g C q b =
      nativeEndPullback g (fun q ↦ C q b) q := by
  rfl

/-- All four companions use the same parameter direction. -/
def nativeKleinParameterCLM (g h : M ≃ₘ⟮I, I⟯ M)
    (C : Time → P →L[ℝ] End) (q : Time) : P →L[ℝ] End :=
  C q + nativeEndPullbackParameterCLM g C q + nativeEndPullbackParameterCLM h C q +
    nativeEndPullbackParameterCLM g (nativeEndPullbackParameterCLM h C) q

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem nativeKleinParameterCLM_apply (g h : M ≃ₘ⟮I, I⟯ M)
    (C : Time → P →L[ℝ] End) (q : Time) (b : P) :
    nativeKleinParameterCLM g h C q b = nativeKleinSum g h (fun q ↦ C q b) q := by
  simp only [nativeKleinParameterCLM, add_apply, nativeEndPullbackParameterCLM_apply]
  rfl

end Pullback

section Parameter

variable {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- At an arbitrary parameter the actual compatible family has the
derivative of its affine Cayley coefficient followed by the same smooth
ball derivative. No parameter direction is chosen independently per fibre. -/
theorem fderiv_nativeCayleyParameterFamily
    (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)
    (J : SmoothAlmostComplexStructure I M)
    (C₀ : ∀ q : Time, EndAt q.2) (C : Time → P →L[ℝ] End)
    (r : ℝ) (pair : P → StripData (I := I) (M := M) σ) (q : Time)
    (hBall : ∀ b,
      ((show End from C₀ q) + C q ((OpenPartialHomeomorph.univBall (0 : P) r) b)).toLinearMap ∈
        (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hExact : ∀ b, (pair b).complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2)
        ((show End from C₀ q) + C q ((OpenPartialHomeomorph.univBall (0 : P) r) b)))
    (b v : P) :
    let θ := OpenPartialHomeomorph.univBall (0 : P) r
    let J' (a : P) : End := (pair a).complexStructure.tangentEndomorphism q
    DifferentiableAt ℝ J' b ∧ fderiv ℝ J' b v =
      fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2))
        ((show End from C₀ q) + C q (θ b)) (C q (fderiv ℝ θ b v)) := by
  let θ := OpenPartialHomeomorph.univBall (0 : P) r
  let A₀ : End := J.toEndomorphism q.2
  let Z : End := (show End from C₀ q) + C q (θ b)
  have hu : IsUnit (1 - Z) := by
    let _ : NormedAddCommGroup (TangentSpace I q.2) := cayleyTangentNorm q.2
    let _ : NormedSpace ℝ (TangentSpace I q.2) := inferInstanceAs (NormedSpace ℝ E)
    let _ : FiniteDimensional ℝ (TangentSpace I q.2) := inferInstanceAs (FiniteDimensional ℝ E)
    exact SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (hBall b))
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hF : DifferentiableAt ℝ (compatibleCayleyFormula A₀) Z := by
    have hFormula := SymplecticForm.contMDiffAt_mul_one_add_ringInverse (I := 𝓘(ℝ, End))
      (n := 1) (A := fun _ ↦ A₀) (C := id) contMDiffAt_const contMDiffAt_id hu
    exact hFormula.contDiffAt.differentiableAt one_ne_zero
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  have hCoeff := ((C q).hasFDerivAt.comp b
    (hθ.differentiable (by simp) b).hasFDerivAt).const_add (show End from C₀ q)
  have hD := hF.hasFDerivAt.comp b hCoeff
  have hMap : (fun a : P ↦ compatibleCayleyFormula A₀ ((show End from C₀ q) + C q (θ a))) =
      fun a ↦ (show End from (pair a).complexStructure.tangentEndomorphism q) :=
    funext fun a ↦ (hExact a).symm
  change HasFDerivAt (fun a : P ↦ compatibleCayleyFormula A₀ ((show End from C₀ q) + C q (θ a))) _ b at hD
  rw [hMap] at hD
  exact ⟨hD.differentiableAt, by
    simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hD.fderiv v⟩

end Parameter

end JainFirst.Native.Slice.Block.F3
