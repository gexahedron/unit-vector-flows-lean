module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualTranslation
public import JainFirst.Pairwise.CobordismFixedBoundaryNormalizedSlice
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.NativeInterface.V2.Analysis

/-!
# The normalized physical translation slice in the signed-index comparison

The same original weighted section used for the signed Maslov comparison
gets its physical completed translation jet and exact index-minus-one
bounded linear slice. The decay is that of its own certified frame.
This is a linear index assertion, not a nonlinear quotient chart.
-/

public noncomputable section

open Bundle Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 180000

/-- The normalized restriction on a fixed original state and equation
carrier. Keeping the carriers abstract here also keeps their already
chosen normed structure through the second submodule restriction. -/
@[expose] def MixedStageCobordismRelativeLinearSliceConclusion
    {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : V → Z) (L : V →L[ℝ] Z) (orbit : V) (slice : V →L[ℝ] ℝ) (k : ℤ) : Prop :=
  HasFDerivAt (fun v : slice.ker ↦ f (slice.ker.subtypeL v)) (L.comp slice.ker.subtypeL) 0 ∧
  StripIndexRealization (B := slice.ker) L slice orbit
    (ContinuousLinearEquiv.refl ℝ slice.ker) (L.comp slice.ker.subtypeL) (k - 1) ∧
  (Function.Surjective (L.comp slice.ker.subtypeL) ↔ Function.Surjective L)

variable (D : Type) [Fintype D]
local notation "Pt" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D
local notation "ds" => ((1,0) : Pt)
local notation "dt" => ((0,1) : Pt)

local instance mixedStageCobordismRelativePhysicalSliceExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)} {j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D)}

variable {A : StripData (nativeForm D)} {L₀ L₁ : Set (Xₘ D)}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
  {T : CobordismFixedBoundaryCompactTube (actualInclusion D) j₀ j₁ u.map F.matrix} {δ : ℝ}

/-- A nonzero physical translation jet in this exact section, with the
index of this section's literal linear restriction. -/
@[expose] def MixedStageCobordismRelativePhysicalSliceAt
    (C : CobordismFixedBoundarySpatialSectionData A T δ (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ u.map F.frame h₀ h₁)) : Prop :=
  ∃ (orbit : StripW1p δ (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ u.map F.frame h₀ h₁) 4) (slice : StripW1p δ (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ u.map F.frame h₀ h₁) 4 →L[ℝ] ℝ),
    (orbit.val : Pt → (Rₘ D) × (Rₘ D) × (Rₘ D)) =ᵐ[volume.restrict openStrip]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Pt) (Iₘ D) (stripMap u.map) z ds)) ∧ orbit ≠ 0 ∧
      MixedStageCobordismRelativeLinearSliceConclusion C.sectionMap C.linearization orbit slice
        (fderiv ℝ C.sectionMap 0).index

/-- The physical translated field realizes the index-minus-one slice in
the already chosen actual derivative; no independently chosen frame or
nonlinear section is substituted. -/
theorem mixedStageCobordismRelativePhysicalSliceAt_of_actualEnd
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hn : u.Nonstationary)
    (C : CobordismFixedBoundarySpatialSectionData A T δ (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ u.map F.frame h₀ h₁))
    (hFred : (fderiv ℝ C.sectionMap 0).IsFredholm) {r : ℝ} (hr : 0 < r) (hδ : δ < r)
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) (u.map (side b,mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|))) :
    MixedStageCobordismRelativePhysicalSliceAt D (j₀ := j₀) (j₁ := j₁) u F h₀ h₁ C := by
  let x (b : Bool) := u.map (side (!b),mid)
  have hRead' (b : Bool) : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) (x b) b r := by
    cases b
    · exact hRead true
    · exact hRead false
  obtain ⟨K,hK,hBd⟩ := exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  obtain ⟨Z,_,hZ⟩ := exists_cobordismFixedBoundary_actualLongitudinalDecay
    (actualInclusion D) u.map F u.smooth hr.le hRead' hK hBd
  have hDec (z : Pt) (hz : z ∈ closedStrip) (_ : (0 : ℝ) ≤ |z.1|) :
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z dt)‖ ≤
        Z * Real.exp (-(r * |z.1|)) := by simpa only [neg_mul] using hZ z hz
  obtain ⟨orbit,slice,hReadOrbit,hNe,hNorm,hKer⟩ :=
    exists_cobordismFixedBoundary_actualWeightedTranslationKernel u hZero hn F h₀ h₁ C hδ hDec
  refine ⟨orbit,slice,hReadOrbit,hNe,?_⟩
  have hD := C.section_hasFDerivAt_zero.fderiv
  rw [hD] at hFred ⊢
  exact C.normalizedSlice_index orbit slice hNorm hKer hFred rfl

end JainFirst.Pairwise
