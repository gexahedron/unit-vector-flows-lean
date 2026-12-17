module

public import JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryReweightSection
public import JainFirst.Pairwise.CobordismFixedBoundaryActualKernelCertificate
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# The actual variable-J fixed-boundary derivative on one weight window

The finite literal transverse chord carrier fixes the geometric tail
rate and a positive Fredholm weight window before the strip or its frame
is chosen. The tube and cutoff radii can still depend on the strip. This
is a Fredholmness theorem, not uniform bounds on inverses or regularity.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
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

local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))
set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)

/-- A single interval below the fixed-end spectral and geometric decay
rates works for the true derivative of the same geometrically realized
section for every original zero-H strip in a certified common-form
frame. The frame and chart appear after the interval, not before. -/
theorem exists_cobordismFixedBoundary_uniform_actualWeightedFredholm
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (hFinite : Finite Ch)
    (hTrans : ∀ (g : Ch) (p : N₀) (q : N₁),
      j₀ p = g.val chordStart → j₁ q = g.val chordStart → Transverse p q) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ {input output : Ch} (u : Strip A input output),
        (∀ d, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (u.map (side d,mid)) (!d) r) ∧
        ∀ (F : CobordismFixedBoundaryAmbientFrame i u.map)
          (_hCommon : ∀ q v w, form.eval₂ (u.map q) (F.frame q v) (F.frame q w) =
            form.eval₂ (u.map (mid,mid)) v w)
          (_hF : ∀ d, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|))),
          let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
          ∃ (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
            (C₀ : CobordismFixedBoundarySpatialSectionData A T 0 P),
            ∀ δ : ℝ, 0 ≤ δ → δ < η →
              ∃ C : CobordismFixedBoundarySpatialSectionData A T δ P,
                C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ C.centreSymbol = C₀.centreSymbol ∧
                HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm := by
  obtain ⟨r, hr, hRates⟩ := exists_cobordismFixedBoundary_uniform_actualEndReadoutJets
    hω hJ₀ hL₀ hL₁ hZero hFinite hTrans
  obtain ⟨η, hη, hModels⟩ := exists_cobordismFixedBoundary_uniform_framedEndpointWeights (i := i)
    hω hJ₀ hL₀ hL₁ hZero hFinite hTrans
  refine ⟨r, hr, min η r, lt_min hη hr, min_le_right η r, ?_⟩
  intro input output u
  let g (d : Bool) := if d then input else output
  have hFace' (d : Bool) (t : ChordInterval) : u.map (side d,t) = (g d).val chordStart := by
    cases d
    · exact (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
    · exact (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
  have hFace (d : Bool) (t : ChordInterval) : u.map (side d,t) = u.map (side d,mid) :=
    (hFace' d t).trans (hFace' d mid).symm
  have hRead (d : Bool) : CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
      (u.map (side d,mid)) (!d) r := by
    rw [hFace' d mid]
    cases d
    · exact hRates input output u true
    · exact hRates input output u false
  refine ⟨hRead, ?_⟩
  intro F hCommon hF P
  have hp0 (d : Bool) : ∃ p, j₀ p = (g d).val chordStart := (g d).property.1
  have hq0 (d : Bool) : ∃ q, j₁ q = (g d).val chordStart := by
    obtain ⟨q, hq⟩ := (g d).property.2.1
    exact ⟨q, hq.trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero (g d) chordFinish)⟩
  choose p hp using hp0
  choose q hq using hq0
  have hp' (d : Bool) : j₀ (p d) = u.map (side d,mid) := (hp d).trans (hFace' d mid).symm
  have hq' (d : Bool) : j₁ (q d) = u.map (side d,mid) := (hq d).trans (hFace' d mid).symm
  have hd (d : Bool) : Disjoint (mfderiv I₀ I j₀ (p d)).range (mfderiv I₁ I j₁ (q d)).range :=
    (hTrans (g d) (p d) (q d) (hp d) (hq d)).disjoint
  let x (b : Bool) := u.map (side (!b),mid)
  have hRead' (b : Bool) : CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x b) b r := by
    cases b
    · exact hRead true
    · exact hRead false
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube i j₀ j₁ u.map F.matrix F.frame F.matrix_eq
    u.atLower u.atUpper
  obtain ⟨K, hK, hBd⟩ := exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  obtain ⟨B, _, hB⟩ := exists_cobordismFixedBoundary_boundedActualFeatures i u.map F u.smooth hr.le hRead' hK hBd
  obtain ⟨C₀⟩ := exists_cobordismFixedBoundary_actualSpatialSection u hZero F T u.atLower u.atUpper B hB 0 le_rfl
  refine ⟨T, C₀, ?_⟩
  intro δ hδ hsmall
  have hδη : |δ| < η := by
    simpa only [abs_of_nonneg hδ] using hsmall.trans_le (min_le_left η r)
  have hRaw := cobordismFixedBoundary_actualNativeFredholm_atMeasuredWeight u.atLower u.atUpper C₀ δ hδ
    hω.isNondegenerate hCommon hL₀ hL₁ u.smooth hr hFace hRead hF p q hp' hq' hd
    (fun d ↦ hModels u F d (p d) (q d) (hp' d) (hq' d) δ hδη)
  obtain ⟨C, hC, _, _, _⟩ := C₀.exists_reweight δ hδ
  have hFred : C.linearization.IsFredholm := by
    rw [C.linearization_eq_centreSymbol, hC]
    exact hRaw
  refine ⟨C, C.centre, ?_, hC, C.section_hasFDerivAt_zero, hFred⟩
  simp only [CobordismFixedBoundarySpatialSectionData.sectionMap, SpatialStripTube.spatialSection_zero]

end JainFirst.Pairwise
