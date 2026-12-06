module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionMoving
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces

/-! Specialization of the physical continuation section to both directions
of the already selected cylindrical comparison family, with its exact
selected A, full chords and actual embedded moving lower/fixed upper tracks. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance continuationSelectedFirstOrderLEFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Y" => StripLp (E := Fibre) 4

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (axes : Dart E → Vec3)
  {A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))} {forward : Bool}
  (K : Family G φ edge hRef upper hUpper hR W s axes A forward) (a₀ : Λ)

variable {input : HamiltonianChord A (movingLowerTrack G edge hRef upper hUpper W axes forward chordFinish)
    (upperBrane edge hR s).support}
  {output : HamiltonianChord A (movingLowerTrack G edge hRef upper hUpper W axes forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip (K.family.data a₀) (movingLowerTrack G edge hRef upper hUpper W axes forward)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

local instance continuationSelectedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance continuationSelectedTraceManifold : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The selected comparison section, indexed by the exact given family,
actual strip, true full chord paths and the unchanged original weight. -/
def SelectedNativeSectionAt (δ : ℝ) : Prop :=
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × Λ → Y)
      (L : StripW1p δ planes 4 →L[ℝ] Y) (dParam : Λ →L[ℝ] Y),
      let PD := originalHeightData hRef upper hUpper axes (∅, false)
      S.map 0 = u.map ∧
      (∀ b t, S.map b (chordStart, t) = output.val t ∧
        S.map b (chordFinish, t) = input.val t) ∧
      (∀ b ∈ S.region, ∀ q,
        S.map b (stripParameter q, chordStart) ∈ movingLowerTrack G edge hRef upper hUpper W axes forward (stripParameter q) ∧
        S.map b (stripParameter q, chordFinish) ∈ (upperBrane edge hR s).support) ∧
      (∀ b ∈ S.core, ∀ q v, S.frame b (q,0) v ∈ planes false q ↔
        (lowerBrane G φ edge PD (K.lower_slice_smooth (stripParameter q))).TangentAt
          (stripMap (S.map b) (q,0)) v) ∧
      (∀ b ∈ S.core, ∀ q v, S.frame b (q,1) v ∈ planes true q ↔
        (upperBrane edge hR s).TangentAt (stripMap (S.map b) (q,1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧ Ψ (0, a₀) = 0 ∧
      HasFDerivAt (fun b ↦ Ψ (b, a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod dParam) (0, a₀) ∧
      (∀ b : StripW1p δ planes 4, L b =ᵐ[ν] fun z ↦
        (b.val z).2.1 + S.continuationPrincipalInFrame (K.family.data a₀) z 0 (b.val z).2.2 +
          fderiv ℝ (S.continuationZerothResidualInFrame (K.family.data a₀) z) 0 (b.val z).1) ∧
      (∀ a : Λ, dParam a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ S.frame 0 z
          (continuationNativeResidual (K.family.data a') (S.map 0) z)) a₀ a) ∧
      (∀ b ∈ S.core, ∀ a : Λ,
        ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip ∧
          Ψ (b, a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
            S.frame b z (continuationNativeResidual (K.family.data a) (S.map b) z)) ∧
      (∀ b ∈ S.core, ∀ a : Λ, Ψ (b, a) = 0 ↔
        ∀ z ∈ Floer.openStrip, continuationNativeResidual (K.family.data a) (S.map b) z = 0)

/-- The physical weighted section of the original full s-dependent comparison
for the very same selected family and actual strip. -/
theorem exists_selected_nativeContinuationSection
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    SelectedNativeSectionAt G φ edge hRef upper hUpper hR W s axes K a₀ u δ := by
  unfold SelectedNativeSectionAt
  let P := originalHeightData hRef upper hUpper axes (∅, false)
  let hσ : ContDiff ℝ ∞ W.outgoingProfile := contDiff_cylindricalTestProfile W.H (W.C + 1)
  let lo := lowerEmbedding G φ edge P hσ
  let hi := upperEmbedding edge hR s
  let K₀ := compactSupport edge (originalMovedLower G hRef upper hUpper axes)
  have hlo : range lo = cobordismFixedBoundaryLower W.outgoingProfile K₀ :=
    lowerEmbedding_range G φ edge P hσ
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨planes, S, Ψ, L, B, hCenter, hEnds, hSides, hLo, hHi, hSmooth, hZ, hL, hTot, hState, hParam, hRes, hZero⟩ :=
    exists_planarGauge_nativeContinuationSection W forward lo hi K₀ hlo hω K.family a₀ u hδ hEnd
  refine ⟨planes, S, Ψ, L, B, hCenter, hEnds, hSides, ?_, ?_, hSmooth, hZ, hL, hTot, hState, hParam, hRes, hZero⟩
  · intro b hb q v
    rw [← gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward hσ (stripParameter q)]
    exact hLo b hb q v
  · intro b hb q v
    rw [← gaugeImage_upper_eq_upper edge W forward s (stripParameter q)]
    exact hHi b hb q v

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
