module

public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalAt
public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.StripComplexRealization
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeRelativeAmbientAction

/-! Joint smoothness and surjectivity on the actual original native weighted chart. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis Native.Slice.Block.F3 JainFirst.Native.StripAnalysis JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000

local instance currentHilbertJointFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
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


local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "Time" => (ℝ × M)
local notation "Λ" => HilbertParameters
local notation "End" => (E →L[ℝ] E)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)

/-- The two partials together give the onto derivative of the same smooth original
joint residual near the actual strip, and the same residual agrees with
the actual displaced strip equation on its dense smooth core. -/
theorem exists_cobordismFixedBoundary_hilbertJointSection_at
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (J : SmoothAlmostComplexStructure I M)
    (hCompat : ∀ x, (hform.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (normalize : W → M) {U : Set W} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r)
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
    {K : Set Time} (hK : IsCompact K) (hOff : ∀ q ∉ K, χ (q.1,i q.2) = 0)
    (hFix : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K)
    (hFred : C.linearization.IsFredholm) (hu : u.Nonstationary)
    (hHit : ∃ z ∈ openStrip, χ (z.2,i (stripMap u.map z)) ≠ 0 ∧
      (z.2,i (stripMap u.map z)) ∈ interior (D : Set (ℝ × W)))
    {margin : ℝ} (hMargin : 0 < margin) :
    ∃ (P₀ : Λ → StripLp (E := E) 4) (L : Λ →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧
      Nonempty (CobordismFixedBoundaryNormedJointSection u C B a₀ P₀ L K margin) ∧
      Surjective (C.linearization.coprod L) := by
  obtain ⟨P₀,L,hP,_,hPD,hRead,hOnto⟩ :=
    exists_cobordismFixedBoundary_hilbertUniversalSurjective_at u C hform hZero J hCompat
      normalize hU hN hdom hleft C₀ hSmooth₀ D χ hχ hr B a₀ hBH hBs hCoeff hK hOff hFix hEnd hFred hu hHit
  exact ⟨P₀,L,hP,exists_cobordismFixedBoundary_normedJointSection_at
    u C hZero B a₀ hBH hBs hK.isClosed hFix hEnd P₀ L hPD hRead hMargin,hOnto⟩

end JainFirst.Pairwise
