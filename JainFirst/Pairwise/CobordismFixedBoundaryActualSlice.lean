module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeIndexAndKernel
public import JainFirst.Pairwise.CobordismFixedBoundaryNormalizedSlice

/-!
# The normalized physical translation slice for a genuine zero-H strip

The positive weight interval uses the same compact tube and original
curved traces. The fixed compatible principal measures the unsliced
integer; the actual restricted nonlinear section realizes that integer
less one at the strip.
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
set_option maxHeartbeats 3000000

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

/-- At each sufficiently small positive (or zero) weight, the restriction
to the normalized physical translation slice has the derivative of the
same exact native section and the measured constant-principal index
minus one. This does not assume regularity or assert a nonlinear quotient. -/
theorem exists_cobordismFixedBoundary_actualWeightedIndex_withPhysicalSlice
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
          HasFDerivAt (fun v : slice.ker ↦ C.sectionMap (slice.ker.subtypeL v))
            (C.linearization.comp slice.ker.subtypeL) 0 ∧
          StripIndexRealization (B := slice.ker) C.linearization slice orbit
            (ContinuousLinearEquiv.refl ℝ slice.ker) (C.linearization.comp slice.ker.subtypeL)
            ((stripConstantPrincipal J₀ δ P 4).index - 1) ∧
          (Surjective (C.linearization.comp slice.ker.subtypeL) ↔ Surjective C.linearization) := by
  obtain ⟨T, C₀, ε, hε, hActual⟩ :=
    exists_cobordismFixedBoundary_actualWeightedIndex_withPhysicalKernel
      u hZero hn F hσ hCommon hL₀ hL₁ hr hFace hRead hF p q hp hq hTrans Jstar hStar
  refine ⟨T, C₀, ε, hε, fun δ hδ hsmall ↦ ?_⟩
  obtain ⟨C, orbit, slice, hCs, hFred, hModel, hIndex, hDeriv, hOrbit, hNe, hNorm, hKernel, _⟩ :=
    hActual δ hδ hsmall
  exact ⟨C, orbit, slice, hCs, hFred, hModel, hIndex, hDeriv, hOrbit, hNe, hNorm, hKernel,
    C.normalizedSlice_index orbit slice hNorm hKernel hFred hIndex⟩

end JainFirst.Pairwise
