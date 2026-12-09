module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite

/-!
# Typed reindexing of an original retained continuation problem

This bundle records the geometry already present in a `BreakingFrameFamily`.
It carries no regularity, inverse, zero, residual or continuity conclusion.
Its purpose is to index a finite collection containing both compact and
moving problems without replacing any of their geometric data.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- A record of the original geometry, used only for heterogeneous
indexing. All fields are copied by `ofFrames` from one supplied family. -/
structure OriginalFrameData (δ : ℝ) where
  X : Type
  [normedX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  [finiteX : FiniteDimensional ℝ X]
  H : Type
  [topologyH : TopologicalSpace H]
  I : ModelWithCorners ℝ X H
  M : Type
  [metricM : MetricSpace M]
  [chartedM : ChartedSpace H M]
  [manifoldM : IsManifold I ∞ M]
  Amb : Type
  [normedAmb : NormedAddCommGroup Amb]
  [spaceAmb : NormedSpace ℝ Amb]
  Feature : Type
  [normedFeature : NormedAddCommGroup Feature]
  [spaceFeature : NormedSpace ℝ Feature]
  [properJet : ProperSpace (Feature × (Point →L[ℝ] Feature))]
  form : SmoothTwoForm I M
  K : ContinuationData form
  lower : ChordInterval → Set M
  upper : ChordInterval → Set M
  lowerBrane : ChordInterval → BraneData I M
  upperBrane : ChordInterval → BraneData I M
  incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb
  input : C(ChordInterval, M)
  output : C(ChordInterval, M)
  preglue : ℝ → C(Square, M)
  frames : BreakingFrameFamily incl Feature K δ lower upper lowerBrane upperBrane
    input output preglue

attribute [instance] OriginalFrameData.normedX OriginalFrameData.spaceX
  OriginalFrameData.finiteX OriginalFrameData.topologyH OriginalFrameData.metricM
  OriginalFrameData.chartedM OriginalFrameData.manifoldM OriginalFrameData.normedAmb
  OriginalFrameData.spaceAmb OriginalFrameData.normedFeature OriginalFrameData.spaceFeature
  OriginalFrameData.properJet

namespace OriginalFrameData

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}

/-- Reindex one original family without choosing or changing a field. -/
def ofFrames
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) :
    OriginalFrameData δ where
  X := X
  normedX := inferInstance
  spaceX := inferInstance
  finiteX := inferInstance
  H := H
  topologyH := inferInstance
  I := I
  M := M
  metricM := inferInstance
  chartedM := inferInstance
  manifoldM := inferInstance
  Amb := Amb
  normedAmb := inferInstance
  spaceAmb := inferInstance
  Feature := F
  normedFeature := inferInstance
  spaceFeature := inferInstance
  properJet := inferInstance
  form := form
  K := K
  lower := lower
  upper := upper
  lowerBrane := lowerBrane
  upperBrane := upperBrane
  incl := incl
  input := input
  output := output
  preglue := preglue
  frames := T

/-- The retained framed family is literally the supplied original one. -/
theorem ofFrames_frames
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) :
    (ofFrames T).frames = T := rfl

end OriginalFrameData

/-- Any finite selected collection of original geometric records feeds the
single finite construction, with each residual bound attached to its
literal original frames. -/
theorem nonempty_originalFrameData_corrections {ι : Type} [Finite ι] {δ : ℝ}
    (B : ι → OriginalFrameData δ)
    (phase : ∀ i, ∀ R : Ici (B i).frames.start, framedSource (B i).frames R →L[ℝ] ℝ)
    (A : ∀ i, FramedSliceInverse (B i).frames (phase i))
    (hδ : 0 ≤ δ) (hResidual : ∀ i, ResidualDecay (B i).frames) :
    Nonempty (FiniteFramedCorrections (fun i ↦ (B i).frames) phase A hδ) :=
  nonempty_finiteFramedCorrections (fun i ↦ (B i).frames) phase A hδ hResidual

end JainFirst.Unconditional.ContinuationCoherentCorrections
