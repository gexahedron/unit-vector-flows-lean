module
public import JainFirst.Unconditional.CompactEndFrames.Construct
public import JainFirst.Unconditional.CompactCompositionFrames.Selected
public import JainFirst.Unconditional.CompactEndFrames.Family
public import JainFirst.Unconditional.CompactEndFrames.Sections
public import JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.CompactEndFrames.Translate
public import JainFirst.Unconditional.CompactCompositionFrames.Trace

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The selected compact branes carry the physical equation and its uniform geometry. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndFrames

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

local instance compactEndSelectedFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactAtSelectedDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactAtSelectedDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactAtSelectedJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactCompositionFrames (AmbientFlow Transports)
open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel D

variable {R : RoundTrip E} (m : NondegenerateEnd R.base R.lower R.upper)
  (e : Breaking R) {δ : ℝ}


open JainFirst.Unconditional.CompactCompositionFrames (ambientFlow_exists recovered_brane)
open JainFirst.Unconditional.CompactCompositionInverse (BaseWeight)

theorem nonempty_family (hδ : 0 ≤ δ) (hw : BaseWeight R δ) : Nonempty (Family m e δ) := by
  obtain ⟨F⟩ := ambientFlow_exists (e.chart m)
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
  exact family_of_embeddings m e j₀ j₁
    (by rw [e₀]; exact R.transverse.low_support)
    (by rw [e₁]; exact R.transverse.high_support)
    (recovered_brane R.transverse.low j₀ e₀)
    (recovered_brane R.transverse.high j₁ e₁) F hδ hw

namespace Family

variable {m e} (W : Family m e δ) (L : ℝ) (hL : W.start ≤ L)

def equation := (W.atLength L hL).sectionAt

def joint := (W.atLength L hL).increment.sectionMap

theorem radius : (W.equation L hL).tube.radius = W.coefficients.radius :=
  (W.equation L hL).tube_radius

theorem jet (z : Point) (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap (W.equation L hL).features) S₀ z‖ ≤ W.coefficients.jetBound :=
  (W.equation L hL).features_deriv_le hz

theorem smooth :
    ContDiffOn ℝ ∞ (W.joint L hL) ((W.equation L hL).tube.region ×ˢ (univ : Set ℝ)) :=
  (W.atLength L hL).increment.smooth

theorem physical (x : StripW1p δ (W.equation L hL).planes 4)
    (hx : x ∈ (W.equation L hL).tube.core) (σ : ℝ) (hσ : σ ∈ Ioo (-1 : ℝ) 1) :
    (W.joint L hL (x,σ) : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      (W.equation L hL).tube.frame x z
        (continuationNativeResidual (R.datum (e.length+σ)) ((W.equation L hL).tube.map x) z) :=
  (W.atLength L hL).increment.residual x hx σ hσ

theorem at_zero_increment (x : StripW1p δ (W.equation L hL).planes 4)
    (hx : x ∈ (W.equation L hL).tube.core) :
    W.joint L hL (x,0) = (W.equation L hL).sectionMap x := by
  apply Lp.ext
  have he := W.physical L hL x hx 0 (by constructor <;> norm_num)
  rw [add_zero] at he
  exact he.trans ((W.equation L hL).physical_residual x hx).symm

theorem interior (e : Breaking R) :
    ∃ η > (0:ℝ), ∀ σ ∈ Ioo (-η) η, 0 < e.length+σ ∧ σ ∈ Ioo (-1 : ℝ) 1 := by
  have ht : 0 < e.length := by
    cases e with
    | neg t ht _ _ _ _ _ => exact ht
    | pos t ht _ _ _ _ _ => exact ht
  refine ⟨min e.length 1,lt_min ht zero_lt_one,?_⟩
  rintro σ ⟨hl,hh⟩
  have h₁ := min_le_left e.length 1
  have h₂ := min_le_right e.length 1
  exact ⟨by linarith, by linarith, by linarith⟩

end Family


end JainFirst.Unconditional.CompactEndFrames
