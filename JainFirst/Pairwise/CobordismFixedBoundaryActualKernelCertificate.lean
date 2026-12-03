module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualTranslation
import all JainFirst.Floer.Strip

/-!
# Actual completed section and long translation on a transverse strip

The weighted section and its nonzero physical kernel direction are
constructed from the genuine nonautonomous zero-H strip. The only
extra inputs to the index exclusion are Fredholmness and onto-ness
of that same computed derivative.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "Iᶜ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod Iᶜ Iₚ)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "ds" => ((1, 0) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (D : Type) [Fintype D]
local notation "Rest" => (D → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient Rest
local notation "Iₘ" => (ModelWithCorners.prod Iₜ (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "W" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Independently fixed compatible boundary structures and actual transverse
constant chords give the native weighted section, its actual Fréchet
derivative, and the nonzero completed kernel vector of physical translation
for every sufficiently small weight. This does not assume exponential decay,
a bounded frame, a trivialized linearization, or an index formula. -/
theorem exists_cobordismFixedBoundary_actualWeightedSection_withPhysicalKernel
    {form : SmoothTwoForm Iₘ Target} {A : StripData form}
    (j₀ : SmoothEmbedding I₀ Iₘ ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ Iₘ ∞ N₁ Target)
    {input output : HamiltonianChord A (range j₀) (range j₁)}
    (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hω : form.IsSymplectic)
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hCross : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1)
    (hTrans : ∀ out : Bool, ∃ p : N₀, ∃ q : N₁,
      j₀ p = (if out then output else input).val chordStart ∧
      j₁ q = (if out then output else input).val chordStart ∧
      IsCompl (LinearMap.range (mfderiv I₀ Iₘ j₀ p).toLinearMap)
        (LinearMap.range (mfderiv I₁ Iₘ j₁ q).toLinearMap)) :
    ∃ r > (0 : ℝ),
      ∃ (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u.map)
        (T : CobordismFixedBoundaryCompactTube (cobordismFixedBoundary_fullAmbientInclusion D)
          j₀ j₁ u.map F.matrix),
      (∀ positive : Bool, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|))) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ < r →
        let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
        ∃ (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
          (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
        HasFDerivAt C.sectionMap C.linearization 0 ∧
          (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[volume.restrict openStrip]
            stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
              (mfderiv 𝓘(ℝ, Point) Iₘ (stripMap u.map) z ds)) ∧
          orbit ≠ 0 ∧ slice orbit = 1 ∧ C.linearization orbit = 0 ∧
          (C.linearization.IsFredholm → Surjective C.linearization → 0 < (fderiv ℝ C.sectionMap 0).index) := by
  let i := cobordismFixedBoundary_fullAmbientInclusion D
  let x (out : Bool) : Target := (if out then output else input).val chordStart
  have hFreeze (x : Target) :
      (A.complexStructure.freezeSmooth 0).toEndomorphism x = A.complexStructure.tangentEndomorphism (0, x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact A.complexStructure.freeze_apply 0 x v
  have hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0) := by
    refine ⟨SmoothTwoForm.invariant_iff.mpr ?_, SmoothTwoForm.tames_iff.mpr ?_⟩
    · intro x v w
      change form.eval₂ x ((A.complexStructure.freezeSmooth 0).toEndomorphism x v)
        ((A.complexStructure.freezeSmooth 0).toEndomorphism x w) = _
      rw [hFreeze]
      exact A.invariant 0 x v w
    · intro x v hv
      change 0 < form.eval₂ x v ((A.complexStructure.freezeSmooth 0).toEndomorphism x v)
      rw [hFreeze]
      exact A.tame 0 x v hv
  have hn : u.Nonstationary := by
    by_contra hs
    exact hCross (congrArg (fun c : HamiltonianChord A (range j₀) (range j₁) ↦ (c.val chordStart).1.1)
      (Native.Gluing.stationary_strip_endpoints A hZero u hs))
  have hJets (out : Bool) : ∃ r > (0 : ℝ),
      CobordismFixedBoundaryEndReadoutJets Iₘ (stripMap u.map) (x out) out r := by
    obtain ⟨p, q, hp, hq, ht⟩ := hTrans out
    exact exists_cobordismFixedBoundary_actualEndReadoutJets hω hJ₀ hL₀ hL₁ u hZero out hp hq ht
  obtain ⟨r₀, hr₀, h₀⟩ := hJets false
  obtain ⟨r₁, hr₁, h₁⟩ := hJets true
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hJ (out : Bool) :
      CobordismFixedBoundaryEndReadoutJets Iₘ (stripMap u.map) (x out) out r := by
    cases out
    · exact h₀.of_le (min_le_left _ _)
    · exact h₁.of_le (min_le_right _ _)
  let a (positive : Bool) : Target := x (!positive)
  have ha (positive : Bool) (t : ChordInterval) : u.map (side positive, t) = a positive := by
    cases positive
    · exact (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
    · exact (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
  obtain ⟨F, hF⟩ := exists_cobordismFixedBoundary_certifiedAmbientFrame D u.map u.smooth a ha hr
    (fun positive ↦ hJ (!positive))
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube i j₀ j₁ u.map F.matrix F.frame F.matrix_eq
    u.atLower u.atUpper
  obtain ⟨K, hK, hBound⟩ := exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  obtain ⟨B, _, hB⟩ := exists_cobordismFixedBoundary_boundedActualFeatures i u.map F u.smooth hr.le hJ hK hBound
  obtain ⟨C, _, hC⟩ := exists_cobordismFixedBoundary_actualLongitudinalDecay i u.map F u.smooth hr.le hJ hK hBound
  refine ⟨r, hr, F, T, hF, fun δ hδ hRate ↦ ?_⟩
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  obtain ⟨L⟩ := exists_cobordismFixedBoundary_actualSpatialSection u hZero F T u.atLower u.atUpper B hB δ hδ
  have hC' (z : Point) (hz : z ∈ closedStrip) (_ : (0 : ℝ) ≤ |z.1|) :
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z (0, 1))‖ ≤
        C * Real.exp (-(r * |z.1|)) := by simpa only [neg_mul] using hC z hz
  obtain ⟨orbit, slice, hOrbit, hNe, hSlice, hKer⟩ :=
    exists_cobordismFixedBoundary_actualWeightedTranslationKernel u hZero hn F u.atLower u.atUpper L hRate hC'
  exact ⟨L, orbit, slice, L.section_hasFDerivAt_zero, hOrbit, hNe, hSlice, hKer, fun hFred hOnto ↦
    cobordismFixedBoundary_actualWeightedIndex_pos u hZero hn F u.atLower u.atUpper L hRate hC' hFred hOnto⟩

end JainFirst.Pairwise
