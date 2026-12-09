module

public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalAt
public import JainFirst.Pairwise.CobordismFixedBoundaryCayleyBaseUniqueness

/-! The exact active window and the protected end graphs attach a common
compatible family to the actual universal strip derivative. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis Native.Slice.Block.F3 JainFirst.Native.StripAnalysis JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance currentHilbertRegionFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
local notation "Ω" => openComplexStrip
local notation "μ" => (volume.restrict openComplexStrip : Measure ℂ)
local notation "Time" => (ℝ × M)
local notation "Λ" => HilbertParameters
local notation "End" => (E →L[ℝ] E)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)

/-- The active region criterion suffices at the reference strip of any
current parameter in the common compatible family. -/
theorem exists_cobordismFixedBoundary_hilbertUniversalSurjective_of_activeRegion
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (base : StripData form)
    (normalize : W → M) {U : Set W} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q : Time, (C₀ q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleCayleyBall
        ((base.complexStructure.freezeSmooth 0).almostComplexStructureAt q.2))
    (hBase : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (base.complexStructure.freezeSmooth 0).toEndomorphism q.2)
        (C₀ q))
    (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r)
    (B : Λ → StripData form) (a₀ : Λ)
    (hBH : ∀ a, (B a).hamiltonian = A.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hCoeff : let J := base.complexStructure.freezeSmooth 0
      ∀ a (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
        (B a).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
      (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q))
    (hCurrent : B a₀ = A)
    {O : Set Time} (hK : IsCompact (closure O))
    (hActive : ∀ q : Time, χ (q.1,i q.2) ≠ 0 ↔ q ∈ O)
    (hD : tsupport χ ⊆ interior (D : Set (ℝ × W)))
    (hFrozen : ∀ a q, q ∉ O →
      (B a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ closure O)
    (hFred : C.linearization.IsFredholm) (hu : u.Nonstationary)
    (hHit : ∃ z ∈ openStrip, (z.2,stripMap u.map z) ∈ O) :
    ∃ (P₀ : Λ → StripLp (E := E) 4) (L : Λ →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L a₀ ∧
      (∀ a, P₀ a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z)) ∧
      Surjective (C.linearization.coprod L) := by
  let J := base.complexStructure.freezeSmooth 0
  obtain ⟨hCompat, _, _, _, _⟩ := exists_nativeCayleyBaseField_of_stripData hform base
  have hSmooth₀ := contMDiff_nativeCayleyBaseField_of_reconstructs form hform base C₀ hC₀ hBase
  have hOff (q : Time) (hq : q ∉ closure O) : χ (q.1,i q.2) = 0 := by
    by_contra hn
    exact hq (subset_closure ((hActive q).1 hn))
  have hFix (a : Λ) (q : Time) (ha : a = a₀ ∨ q ∉ closure O) :
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q := by
    rcases ha with rfl | ho
    · rw [hCurrent]
    · have hq : q ∉ O := fun hh ↦ ho (subset_closure hh)
      rw [← hCurrent, hFrozen a q hq, hFrozen a₀ q hq]
  obtain ⟨z, hz, hzO⟩ := hHit
  have hχz := (hActive (z.2,stripMap u.map z)).2 hzO
  exact exists_cobordismFixedBoundary_hilbertUniversalSurjective_at u C hform hZero J hCompat
    normalize hU hN hdom hleft C₀ hSmooth₀ D χ hχ hr B a₀ hBH hBs hCoeff hK hOff hFix
    hEnd hFred hu ⟨z,hz,hχz,hD (subset_tsupport _ hχz)⟩

end JainFirst.Pairwise
