module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyDerivative
public import JainFirst.Native.NativeRelativeAmbientAction
import all JainFirst.Native.NativeRelativeAmbientAction
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeRelativeHilbertFamily

/-! The exact arbitrary-parameter velocity of the compact native
Hilbert family, read in the actual frame at the actual tangent vector. -/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {E H M A V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (i : M → A) (normalize : A → M)

local notation "End" => E →L[ℝ] E
local notation "Λ" => HilbertParameters

/-- The coefficient dictionary evaluated at an actual ambient point. -/
def nativeCompactHilbertAmbientEval (K : Compacts (ℝ × A)) (q : ℝ × A) :
    Λ →L[ℝ] (A →L[ℝ] A) :=
  (BoundedContinuousFunction.evalCLM ℝ q).comp
    ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ).comp
      (smoothAmbientHilbertMap K))

@[simp] theorem nativeCompactHilbertAmbientEval_apply (K : Compacts (ℝ × A)) (q : ℝ × A)
    (b : Λ) : nativeCompactHilbertAmbientEval K q b = smoothAmbientHilbertMap K b q := by
  rw [nativeCompactHilbertAmbientEval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.evalCLM_apply, ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM_apply]
  rfl

/-- At the actual parameter, differentiating the physical tangent
endomorphism and applying it to the retained time direction reads
the one cutoff, ambient synthesis, Cayley derivative and frame. -/
theorem hasFDerivAt_nativeCompactHilbertAmbientAction
    (hσ : σ.IsNondegenerate) (q : ℝ × M) (C₀ : End)
    (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (r : ℝ)
    (pair : Λ → StripData σ) (a : Λ) (v : E) (frame : E →L[ℝ] V)
    (hBall : (C₀ + (show End from nativeRelativeHilbertCoefficient σ J i normalize K χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q)).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hExact : ∀ b, (show End from (pair b).complexStructure.tangentEndomorphism q) =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2)
        (C₀ + (show End from nativeRelativeHilbertCoefficient σ J i normalize K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q))) :
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let C := C₀ + (show End from nativeRelativeHilbertCoefficient σ J i normalize K χ (θ a) q)
    let R := nativeCompatibleAmbientAction σ J i normalize q.2 C v frame
    HasFDerivAt (fun b ↦ frame ((show End from (pair b).complexStructure.tangentEndomorphism q) v))
      (χ (q.1, i q.2) • (R.comp ((nativeCompactHilbertAmbientEval K (q.1,i q.2)).comp (fderiv ℝ θ a)))) a := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let P := nativeCompatibleDirectionCLM σ J q.2
  let S := spatialRestrictEndomorphismCLM (I := I) i normalize q.2
  let read := nativeCompactHilbertAmbientEval K (q.1, i q.2)
  let L := P.comp (S.comp (χ (q.1, i q.2) • read))
  have hL (b : Λ) : L b = (show End from nativeRelativeHilbertCoefficient σ J i normalize K χ b q) := by
    unfold L
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    rfl
  have ha := hasFDerivAt_nativeCayleyParameterFamily_at hσ (J := J) q C₀ L r pair a
    (by rw [hL]; exact hBall) (fun b ↦ by rw [hL]; exact hExact b)
  let ev : End →L[ℝ] V := frame.comp (ContinuousLinearMap.apply ℝ E v)
  have he := ev.hasFDerivAt.comp a ha
  change HasFDerivAt _ _ a
  convert he using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro b
    change (χ (q.1, i q.2) •
      nativeCompatibleAmbientAction σ J i normalize q.2
        (C₀ + (show End from nativeRelativeHilbertCoefficient σ J i normalize K χ (θ a) q)) v frame)
        (read (fderiv ℝ θ a b)) =
      ev (fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2))
        (C₀ + L (θ a)) (L (fderiv ℝ θ a b)))
    rw [hL (θ a)]
    simp only [ev, L, nativeCompatibleAmbientAction, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply, map_smul]
    rfl

end JainFirst.Native.Slice.Block.F3
