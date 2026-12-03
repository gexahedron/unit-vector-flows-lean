module

public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightFredholm
public import JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
public import JainFirst.Pairwise.HamiltonianImageContinuationData

/-!
# Uniform allowed weights on the actual cylindrical product ambient

The common end rate also constructs the same quantitative symplectic
product frame before using the weighted physical derivative. The theorem
does not assume the accompanying frame, nonlinear section, Fredholmness,
or a regular Floer datum.
-/

@[expose] public noncomputable section

open Manifold MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 160000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion D)
local notation "hω" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic D))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {A : StripData (nativeForm D)}

local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))
set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ (Iₘ D) j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ (Iₘ D) j₁ q).toLinearMap)

/-- For the original cylindrical ambient and any fixed transverse finite
zero-H chord carrier of the two Lagrangian embeddings, the actual
weighted full-state derivative is Fredholm on one interval before the
strip, using a constructed physical product rotation frame. -/
theorem exists_cobordismFixedBoundary_product_uniform_actualWeightedFredholm
    (hL₀ : (hω).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (hFinite : Finite Ch)
    (hTrans : ∀ (g : Ch) (p : N₀) (q : N₁),
      j₀ p = g.val chordStart → j₁ q = g.val chordStart → Transverse p q) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ {input output : Ch} (u : Strip A input output),
        ∃ (F : CobordismFixedBoundaryAmbientFrame ι u.map)
          (T : CobordismFixedBoundaryCompactTube ι j₀ j₁ u.map F.matrix),
          let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
          ∃ C₀ : CobordismFixedBoundarySpatialSectionData A T 0 P,
            (∀ d, CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) (u.map (side d,mid)) (!d) r) ∧
            (∀ d, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|))) ∧
            ∀ δ : ℝ, 0 ≤ δ → δ < η →
              ∃ C : CobordismFixedBoundarySpatialSectionData A T δ P,
                C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ C.centreSymbol = C₀.centreSymbol ∧
                HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm := by
  obtain ⟨r, hr, η, hη, hηr, hUniform⟩ := exists_cobordismFixedBoundary_uniform_actualWeightedFredholm
    (i := ι) hω (stripData_freezeSmooth_compatible A 0) hL₀ hL₁ hZero hFinite hTrans
  refine ⟨r, hr, η, hη, hηr, ?_⟩
  intro input output u
  obtain ⟨hRead, hNative⟩ := hUniform u
  let g (d : Bool) := if d then input else output
  have hFace' (d : Bool) (t : ChordInterval) : u.map (side d,t) = (g d).val chordStart := by
    cases d
    · exact (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
    · exact (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
  have hFace (d : Bool) (t : ChordInterval) : u.map (side d,t) = u.map (side d,mid) :=
    (hFace' d t).trans (hFace' d mid).symm
  obtain ⟨F, _, hF, _, hCommon⟩ := exists_mixedStageCobordismRelativeCertifiedRoundFrame D u.map u.smooth
    (fun d ↦ u.map (side d,mid)) hFace hr hRead
  obtain ⟨T, C₀, hSections⟩ := hNative F hCommon hF
  exact ⟨F, T, C₀, hRead, hF, hSections⟩

end JainFirst.Pairwise
