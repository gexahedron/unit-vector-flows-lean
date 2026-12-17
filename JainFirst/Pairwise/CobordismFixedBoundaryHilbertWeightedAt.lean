module

public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedAt
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertAmbientDerivative
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeRelativeAmbientAction

/-! The weighted native Hilbert derivative is exactly the original
physical ambient dictionary action at a current parameter. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance currentHilbertWeightedFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)


local notation "Time" => (ℝ × M)
local notation "Λ" => HilbertParameters
local notation "End" => (E →L[ℝ] E)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)

/-- The literal strong residual at the actual centre has the exact
original L4 parameter derivative of the same Hilbert family, not a
surrogate finite approximation. -/
theorem exists_cobordismFixedBoundary_hilbertWeightedDerivative_at
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (J : SmoothAlmostComplexStructure I M)
    (normalize : W → M) (C₀ : ∀ q : Time, EndAt q.2)
    (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (r : ℝ)
    (B : Λ → StripData form) (a₀ : Λ)
    (hBH : ∀ a, (B a).hamiltonian = A.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hCoeff : ∀ a (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
        (B a).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
      (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q))
    {K : Set Time} (hK : IsClosed K)
    (hFix : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K) :
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let c (q : Time) := C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ (θ a₀) q
    ∃ (P₀ : Λ → StripLp (E := E) 4) (L : Λ →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L a₀ ∧
      (∀ a, P₀ a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z)) ∧
      ∀ a, L a =ᵐ[ν] fun z ↦
        let q : Time := (z.2,stripMap u.map z)
        Real.exp (δ * |z.1|) • (χ (q.1,i q.2) •
          nativeCompatibleAmbientAction form J i normalize q.2 (c q)
            (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt)
            (F.frame (stripParameter z.1, chordParameter z.2)).symm.toContinuousLinearMap
            (smoothAmbientHilbertMap D (fderiv ℝ θ a₀ a) (q.1,i q.2))) := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let read (q : Time) (a : Λ) : End := (B a).complexStructure.tangentEndomorphism q
  let direction (q : Time) := fderiv ℝ (read q) a₀
  have hVel (q : Time) : HasFDerivAt (read q) (direction q) a₀ := by
    let P := nativeCompatibleDirectionCLM form J q.2
    let S := spatialRestrictEndomorphismCLM (I := I) i normalize q.2
    let R := nativeCompactHilbertAmbientEval D (q.1, i q.2)
    let L := P.comp (S.comp (χ (q.1,i q.2) • R))
    have hL (b : Λ) : L b = (show End from nativeRelativeHilbertCoefficient form J i normalize D χ b q) := by
      unfold L P S R
      simp only [ContinuousLinearMap.comp_apply, smul_apply, nativeCompactHilbertAmbientEval_apply,
        nativeCompatibleDirectionCLM_apply, spatialRestrictEndomorphismCLM_apply,
        nativeRelativeHilbertCoefficient]
    have d := hasFDerivAt_nativeCayleyParameterFamily_at hform (J := J) q (show End from C₀ q) L r B a₀
      (by rw [hL]; exact (hCoeff a₀ q).1) (fun b ↦ by rw [hL]; exact (hCoeff b q).2)
    exact d.differentiableAt.hasFDerivAt
  obtain ⟨P₀,L,hP,hSmooth,hL,hRead,hApply⟩ :=
    exists_cobordismFixedBoundary_parameterized_weightedDerivative_at u C hZero direction B a₀
      hBH hBs hVel hK hFix hEnd
  refine ⟨P₀,L,hP,hSmooth,hL,hRead,?_⟩
  intro a
  filter_upwards [hApply a] with z hz
  let q : Time := (z.2,stripMap u.map z)
  let v : E := mfderiv 𝓘(ℝ,Point) I (stripMap u.map) z dt
  let frame : E →L[ℝ] E :=
    (F.frame (stripParameter z.1,chordParameter z.2)).symm.toContinuousLinearMap
  let ev : End →L[ℝ] E := frame.comp (ContinuousLinearMap.apply ℝ E v)
  have he := ev.hasFDerivAt.comp a₀ (hVel q)
  have hd := hasFDerivAt_nativeCompactHilbertAmbientAction i normalize (J := J)
    hform q (show End from C₀ q) D χ r B a₀ v frame (hCoeff a₀ q).1 (fun b ↦ (hCoeff b q).2)
  have hp := congrArg (fun T : Λ →L[ℝ] E ↦ T a) (he.fderiv.symm.trans hd.fderiv)
  rw [hz]
  congr 1
  change frame (direction q a v) = χ (q.1, i q.2) •
    nativeCompatibleAmbientAction form J i normalize q.2
      (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ (θ a₀) q)
      v frame (smoothAmbientHilbertMap D (fderiv ℝ θ a₀ a) (q.1,i q.2))
  simpa only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    smul_apply, nativeCompactHilbertAmbientEval_apply] using hp

end JainFirst.Pairwise
