module

public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightIndex
public import JainFirst.Pairwise.CobordismFixedBoundaryNormalizedSlice
public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightFredholm

/-!
# The same actual physical translation slice at every allowed weight

The exact physical longitudinal field is placed in each supplied native
section, without changing its centre or selecting another interval. The
full Fredholm integer is anchored at the original zero-weight section;
the normalized restriction has that integer minus one.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Point" => (ℝ × ℝ)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {input output : HamiltonianChord A (range j₀) (range j₁)}

/-- A linear slice of the actual weighted section at the given original
nonstationary strip. The raw jet is the literal physical translation,
and the restriction is of the same nonlinear map in its own chart. -/
def CobordismFixedBoundaryPhysicalSliceAt (u : Strip A input output)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix} {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper))
    (index : ℤ) : Prop :=
  let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  ∃ (orbit : StripW1p δ P 4) (slice : StripW1p δ P 4 →L[ℝ] ℝ),
    (orbit.val : Point → E × E × E) =ᵐ[volume.restrict openStrip]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)) ∧
    orbit ≠ 0 ∧ slice orbit = 1 ∧ C.linearization orbit = 0 ∧
    HasFDerivAt (fun v : slice.ker ↦ C.sectionMap (slice.ker.subtypeL v))
      (C.linearization.comp slice.ker.subtypeL) 0 ∧
    StripIndexRealization (B := slice.ker) C.linearization slice orbit
      (ContinuousLinearEquiv.refl ℝ slice.ker) (C.linearization.comp slice.ker.subtypeL)
      (index - 1) ∧
    (Surjective (C.linearization.comp slice.ker.subtypeL) ↔ Surjective C.linearization)

omit [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The original one-window sections gain exact index constancy and the
normalized physical slice at every weight in that very window. The
stationary case retains the full operator and does not lose a dimension. -/
theorem cobordismFixedBoundary_actualWeightedIndexSlice_of_uniformSections
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
    (C₀ : CobordismFixedBoundarySpatialSectionData A T 0
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper))
    {r η : ℝ} (hr : 0 < r) (hηr : η ≤ r)
    (hRead : ∀ d, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
      (u.map (side d,mid)) (!d) r)
    (hF : ∀ d, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|)))
    (hSections : ∀ δ : ℝ, 0 ≤ δ → δ < η →
      ∃ C : CobordismFixedBoundarySpatialSectionData A T δ
        (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper),
        C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ C.centreSymbol = C₀.centreSymbol ∧
        HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm) :
    ∀ δ : ℝ, 0 ≤ δ → δ < η →
      ∃ C : CobordismFixedBoundarySpatialSectionData A T δ
        (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper),
        C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ C.centreSymbol = C₀.centreSymbol ∧
        HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm ∧
        C.linearization.index = C₀.linearization.index ∧
        (u.Nonstationary → CobordismFixedBoundaryPhysicalSliceAt u F C C₀.linearization.index) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  have hRaw (a : ℝ) (ha : 0 ≤ a) (haη : a < η) : (stripJetOperator a P 4 C₀.centreSymbol).IsFredholm := by
    obtain ⟨C, _, _, hSym, _, hL⟩ := hSections a ha haη
    rwa [C.linearization_eq_centreSymbol, hSym] at hL
  have hA : ∀ᵐ z ∂volume.restrict openStrip, ∀ v : E, C₀.centreSymbol z (0,v,0) = v :=
    C₀.centreSymbol_ae.mono (fun _ hz v ↦ by simp [hz])
  have hIndex := cobordismFixedBoundary_stripJetOperator_index_eq_zeroWeight_of_interval P
    C₀.centreSymbol hA hRaw
  let x (b : Bool) := u.map (side (!b),mid)
  have hRead' (b : Bool) : CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x b) b r := by
    cases b
    · exact hRead true
    · exact hRead false
  obtain ⟨K, hK, hBound⟩ := exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  obtain ⟨Z, _, hDecay⟩ := exists_cobordismFixedBoundary_actualLongitudinalDecay i u.map F u.smooth hr.le hRead'
    hK hBound
  have hDecay' (z : Point) (hz : z ∈ closedStrip) (_ : (0 : ℝ) ≤ |z.1|) :
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z dt)‖ ≤
        Z * Real.exp (-(r * |z.1|)) := by simpa only [neg_mul] using hDecay z hz
  intro δ hδ hsmall
  obtain ⟨C, hMap, hZeroC, hSym, hFD, hFred⟩ := hSections δ hδ hsmall
  have hI : C.linearization.index = C₀.linearization.index := by
    rw [C.linearization_eq_centreSymbol, C₀.linearization_eq_centreSymbol, hSym]
    exact hIndex δ hδ hsmall
  refine ⟨C, hMap, hZeroC, hSym, hFD, hFred, hI, ?_⟩
  intro hn
  obtain ⟨orbit, slice, hJet, hNe, hNorm, hKer⟩ :=
    exists_cobordismFixedBoundary_actualWeightedTranslationKernel u hZero hn F u.atLower u.atUpper C
      (hsmall.trans_le hηr) hDecay'
  exact ⟨orbit, slice, hJet, hNe, hNorm, hKer, C.normalizedSlice_index orbit slice hNorm hKer hFred hI⟩

end JainFirst.Pairwise
