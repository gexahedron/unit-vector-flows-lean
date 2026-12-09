module

public import JainFirst.Pairwise.CobordismFixedBoundaryUniformProductWeight
public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightSlice

/-!
# Exact index and translation slice on the actual product weight window

This supplies the same index and its normalized linear subtraction at
every weight already admitted by the actual finite-end Fredholm theorem.
No second weight window, new frame, or reselected native strip is used.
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

/-- All the same native weighted product derivatives have the zero-weight
index, and every nonstationary derivative restricts to its physical
normalized linear slice with exactly one less. All original end data
and the genuine common weight interval are retained. -/
theorem exists_cobordismFixedBoundary_product_uniform_actualWeightedIndexSlice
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
                HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm ∧
                C.linearization.index = C₀.linearization.index ∧
                (u.Nonstationary → CobordismFixedBoundaryPhysicalSliceAt u F C C₀.linearization.index) := by
  obtain ⟨r, hr, η, hη, hηr, hUniform⟩ :=
    exists_cobordismFixedBoundary_product_uniform_actualWeightedFredholm D j₀ j₁ hL₀ hL₁ hZero hFinite hTrans
  refine ⟨r, hr, η, hη, hηr, ?_⟩
  intro input output u
  obtain ⟨F, T, C₀, hRead, hF, hSections⟩ := hUniform u
  exact ⟨F, T, C₀, hRead, hF,
    cobordismFixedBoundary_actualWeightedIndexSlice_of_uniformSections u hZero F C₀ hr hηr
      hRead hF hSections⟩

end JainFirst.Pairwise
