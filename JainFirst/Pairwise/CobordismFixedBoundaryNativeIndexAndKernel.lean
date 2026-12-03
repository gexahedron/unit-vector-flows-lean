module

public import JainFirst.Pairwise.CobordismFixedBoundaryFredholmKernel
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeIndexComparison

/-!
# The actual weighted derivative, its normalized index and translation

The reference comparison and the physical translation apply to the same
section. If the measured constant-principal index is zero, a nonstationary
strip cannot have an onto derivative; no onto or index premise is used to
construct that derivative or its Fredholm comparison.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis
open Floer.V4 (stripTransportMidpoint)
open Native.Slice.Block (stripConstantPrincipal)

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

/-- The selected native zero-H strip has a Fredholm derivative with its
physical translation in the kernel. The signed integer is the index of a
fixed compatible principal on the same curved trace domain. A zero value
of that index therefore obstructs onto-ness for a nonstationary strip. -/
theorem exists_cobordismFixedBoundary_actualWeightedIndex_withPhysicalKernel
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
    (hTrans : ∀ b, Disjoint (mfderiv I₀ I j₀ (p b)).range (mfderiv I₁ I j₁ (q b)).range)
    (Jstar : AlmostComplexStructure E) (hStar : (hσ.symplecticFormAt (u.map (mid,mid))).Compatible Jstar) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
    let J₀ := Jstar.toLinearMap.toContinuousLinearMap
    ∃ (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
      (C₀ : CobordismFixedBoundarySpatialSectionData A T 0 P),
      ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < η →
        ∃ (C : CobordismFixedBoundarySpatialSectionData A T δ P)
          (orbit : StripW1p δ P 4) (slice : StripW1p δ P 4 →L[ℝ] ℝ),
          C.centreSymbol = C₀.centreSymbol ∧ C.linearization.IsFredholm ∧
          (stripConstantPrincipal J₀ δ P 4).IsFredholm ∧
          C.linearization.index = (stripConstantPrincipal J₀ δ P 4).index ∧
          HasFDerivAt C.sectionMap C.linearization 0 ∧
          (orbit.val : Point → E × E × E) =ᵐ[volume.restrict openStrip]
            stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
              (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)) ∧
          orbit ≠ 0 ∧ slice orbit = 1 ∧ C.linearization orbit = 0 ∧
          ((stripConstantPrincipal J₀ δ P 4).index = 0 → ¬Surjective C.linearization) := by
  let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  let J₀ := Jstar.toLinearMap.toContinuousLinearMap
  obtain ⟨T, C₀, _, ε, hε, hKernel⟩ := exists_cobordismFixedBoundary_actualWeightedFredholm_withPhysicalKernel
    u hZero hn F hσ hCommon hL₀ hL₁ hr hFace hRead hF p q hp hq hTrans
  obtain ⟨ε', hε', hIndex⟩ := exists_cobordismFixedBoundary_actualNative_index_eq_constant
    u.atLower u.atUpper C₀ hσ hCommon hL₀ hL₁ u.smooth hr hFace hRead hF p q hp hq hTrans Jstar hStar
  refine ⟨T, C₀, min ε ε', lt_min hε hε', ?_⟩
  intro δ hδ hsmall
  obtain ⟨C, orbit, slice, hCs, hCF, _, hD, hOrbit, hNe, hSlice, hKer, hPos⟩ :=
    hKernel δ hδ (hsmall.trans_le (min_le_left _ _))
  obtain ⟨_, hCompFred, hI⟩ := hIndex δ
    (by simpa only [abs_of_nonneg hδ] using hsmall.trans_le (min_le_right ε ε'))
  have hCI : C.linearization.index = (stripConstantPrincipal J₀ δ P 4).index := by
    rw [C.linearization_eq_centreSymbol, hCs]
    exact hI
  refine ⟨C, orbit, slice, hCs, hCF, hCompFred, hCI, hD, hOrbit, hNe, hSlice, hKer, ?_⟩
  intro hModelZero hOnto
  have h := hPos hOnto
  rw [hD.fderiv, hCI, hModelZero] at h
  exact (lt_irrefl (0 : ℤ)) h

end JainFirst.Pairwise
