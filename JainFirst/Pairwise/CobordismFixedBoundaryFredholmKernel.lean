module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryReweightSection
public import JainFirst.Pairwise.CobordismFixedBoundaryActualKernelCertificate

/-!
# The same actual zero-H section is Fredholm and has its physical kernel

The unweighted parametrix is assembled first. The exact weight transport
then gives a single positive interval of weights. The geometric tube, its
coefficient readout and the longitudinal translation all belong to that
same selected section, not to independent comparison spaces.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis
open Floer.V4 (stripTransportMidpoint)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm I M} {A : StripData form}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {input output : HamiltonianChord A (range j₀) (range j₁)}

/-- The nonstationary zero-H strip in a true common-form physical frame
has a genuine Fredholm derivative and a nonzero physical translation
kernel at each sufficiently small positive (or zero) weight. Surjectivity
is needed only to conclude strict positivity of this exact index. -/
theorem exists_cobordismFixedBoundary_actualWeightedFredholm_withPhysicalKernel
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hn : u.Nonstationary)
    (F : CobordismFixedBoundaryAmbientFrame i u.map) (hσ : form.IsNondegenerate)
    (hCommon : ∀ q v w, form.eval₂ (u.map q) (F.frame q v) (F.frame q w) =
      form.eval₂ (u.map (mid,mid)) v w)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    {r : ℝ} (hr : 0 < r) (hFace : ∀ b t, u.map (side b,t) = u.map (side b,mid))
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (u.map (side b,mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|)))
    (p : Bool → N₀) (q : Bool → N₁)
    (hp : ∀ b, j₀ (p b) = u.map (side b,mid)) (hq : ∀ b, j₁ (q b) = u.map (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ I j₀ (p b)).range (mfderiv I₁ I j₁ (q b)).range) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
    ∃ (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
      (C₀ : CobordismFixedBoundarySpatialSectionData A T 0 P),
      C₀.linearization.IsFredholm ∧ ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < η →
        ∃ (C : CobordismFixedBoundarySpatialSectionData A T δ P)
          (orbit : StripW1p δ P 4) (slice : StripW1p δ P 4 →L[ℝ] ℝ),
          C.centreSymbol = C₀.centreSymbol ∧ C.linearization.IsFredholm ∧
          C.linearization.index = C₀.linearization.index ∧ HasFDerivAt C.sectionMap C.linearization 0 ∧
          (orbit.val : Point → E × E × E) =ᵐ[volume.restrict openStrip]
            stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
              (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)) ∧
          orbit ≠ 0 ∧ slice orbit = 1 ∧ C.linearization orbit = 0 ∧
          (Surjective C.linearization → 0 < (fderiv ℝ C.sectionMap 0).index) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  let x (b : Bool) := u.map (side (!b),mid)
  have hRead' (b : Bool) : CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x b) b r := by
    cases b
    · exact hRead true
    · exact hRead false
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube i j₀ j₁ u.map F.matrix F.frame F.matrix_eq
    u.atLower u.atUpper
  obtain ⟨K, hK, hBd⟩ := exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  obtain ⟨B, _, hB⟩ := exists_cobordismFixedBoundary_boundedActualFeatures i u.map F u.smooth hr.le hRead' hK hBd
  obtain ⟨Z, _, hZ⟩ := exists_cobordismFixedBoundary_actualLongitudinalDecay i u.map F u.smooth hr.le hRead' hK hBd
  obtain ⟨C₀⟩ := exists_cobordismFixedBoundary_actualSpatialSection u hZero F T u.atLower u.atUpper B hB 0 le_rfl
  have hFred₀ := cobordismFixedBoundary_actualNativeFredholm_zeroWeight u.atLower u.atUpper C₀ hσ hCommon
    hL₀ hL₁ u.smooth hr hFace hRead hF p q hp hq hTrans
  have hExact : ∀ᵐ z ∂volume.restrict openStrip, ∀ v : E, C₀.centreSymbol z (0,v,0) = v :=
    C₀.centreSymbol_ae.mono (fun _ hz v ↦ by simp [hz])
  obtain ⟨ε, hε, hWeighted⟩ := exists_cobordismFixedBoundary_smallWeight_fredholm_of_unweighted P C₀.centreSymbol hExact hFred₀
  refine ⟨T, C₀, by rw [C₀.linearization_eq_centreSymbol]; exact hFred₀, min ε r, lt_min hε hr, ?_⟩
  intro δ hδ hδ'
  obtain ⟨C, hC, _, _, _⟩ := C₀.exists_reweight δ hδ
  obtain ⟨hFD, hI⟩ := hWeighted δ (by simpa only [abs_of_nonneg hδ] using hδ'.trans_le (min_le_left ε r))
  have hFDC : C.linearization.IsFredholm := by
    rw [C.linearization_eq_centreSymbol, hC]
    exact hFD
  have hIndex : C.linearization.index = C₀.linearization.index := by
    rw [C.linearization_eq_centreSymbol, C₀.linearization_eq_centreSymbol, hC]
    exact hI
  have hRate : δ < r := hδ'.trans_le (min_le_right ε r)
  have hZ' (z : Point) (hz : z ∈ closedStrip) (_ : (0 : ℝ) ≤ |z.1|) :
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z dt)‖ ≤
        Z * Real.exp (-(r * |z.1|)) := by simpa only [neg_mul] using hZ z hz
  obtain ⟨orbit, slice, hOrb, hNe, hSlice, hKer⟩ :=
    exists_cobordismFixedBoundary_actualWeightedTranslationKernel u hZero hn F u.atLower u.atUpper C hRate hZ'
  exact ⟨C, orbit, slice, hC, hFDC, hIndex, C.section_hasFDerivAt_zero, hOrb, hNe, hSlice, hKer,
    fun hOnto ↦ cobordismFixedBoundary_actualWeightedIndex_pos u hZero hn F u.atLower u.atUpper C hRate hZ' hFDC hOnto⟩

end JainFirst.Pairwise
