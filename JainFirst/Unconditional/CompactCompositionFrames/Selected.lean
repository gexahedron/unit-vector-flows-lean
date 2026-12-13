module

public import JainFirst.Unconditional.CompactCompositionFrames.Construct

/-! Restore the actual boundary branes and retain the equation of the selected relative datum at the original weight. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactSelectedFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactSelectedDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactSelectedDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactSelectedJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


variable {R : RoundTrip E} (p : R.Matched) {δ : ℝ}

theorem recovered_brane (low : BraneData Iₛ Target) [low.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] (j₀ : SmoothEmbedding low.model Iₛ ∞ low.carrier Target)
    (hl : ⇑j₀ = low.embedding) : cobordismFixedBoundary_embeddingBrane j₀ = low := by
  cases low
  simp only [cobordismFixedBoundary_embeddingBrane, hl]

theorem nonempty_family (m : NondegenerateEnd R.base R.lower R.upper)
    (hδ : 0 ≤ δ) : Nonempty (Family p δ) := by
  obtain ⟨F⟩ := ambientFlow_exists p.chart
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  have := R.transverse.low_manifold
  have := R.transverse.high_manifold
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding R.transverse.low.embedding
    R.transverse.nondegenerate.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding R.transverse.high.embedding
    R.transverse.nondegenerate.2.1.isSmoothEmbedding
  have e₀ : ⇑j₀ = R.transverse.low.embedding := by
    simp only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have e₁ : ⇑j₁ = R.transverse.high.embedding := by
    simp only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  exact nonempty_family_of_embeddings p j₀ j₁
    (by rw [e₀]; exact R.transverse.low_support)
    (by rw [e₁]; exact R.transverse.high_support)
    (recovered_brane R.transverse.low j₀ e₀)
    (recovered_brane R.transverse.high j₁ e₁) m F hδ

namespace Family

variable {p} (W : Family p δ) (T : ℝ) (hT : W.start ≤ T)

def equation := (W.atLength T hT).sectionAt

theorem radius : (W.equation T hT).tube.radius = W.coefficients.radius :=
  (W.equation T hT).tube_radius

theorem smooth :
    ContDiffOn ℝ ∞ (W.equation T hT).sectionMap (W.equation T hT).tube.region :=
  (W.equation T hT).sectionMap_smooth

theorem physical :
    ((W.equation T hT).sectionMap 0 : Point → Fibre) =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (δ * |z.1|) • (W.equation T hT).tube.frame 0 z
        (continuationNativeResidual (R.datum T) (p.preglue T) z) :=
  (W.equation T hT).sectionMap_zero_ae

theorem jet (z : Point) (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap (W.equation T hT).features) S₀ z‖ ≤ W.coefficients.jetBound :=
  (W.equation T hT).features_deriv_le hz

theorem small (hδ : 0 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ h : W.start ≤ t, ‖(W.equation t h).sectionMap 0‖ < ε := by
  filter_upwards [p.framed_small W.coefficients hδ hε] with t ht
  exact fun h ↦ ht (W.equation t h)

end Family

end JainFirst.Unconditional.CompactCompositionFrames
