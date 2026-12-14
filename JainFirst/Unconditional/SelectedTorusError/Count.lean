module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.SelectedTorusError.Word
public import JainFirst.Unconditional.CompactBasedHomotopies.Subsequence
public import JainFirst.Unconditional.SelectedTorusError.Closed
public import JainFirst.Unconditional.CompactBasedHomotopies.Matrix

import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative

/-! Apply the closed-word comparison to the two products of the selected matrices. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.SelectedTorusError

open JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance basedCountFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {δ : ℝ}

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν



open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.RelativeHomotopyChartCover
  JainFirst.NativeInterface
  JainFirst.Pairwise.NativeRelativeContinuationSection

local notation "Low" => R.transverse.low
local notation "High" => R.transverse.high
local notation "labels" => stripLabels R.transverse.low.support R.transverse.high.support



open JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationChordEnds

local notation "cl" w:max => signedSquareClass labels false true
  (ContinuationStrip.map w)
  (fun t ↦ R.transverse.low_support.symm.subset (ContinuationStrip.atLower w t))
  (fun t ↦ R.transverse.high_support.symm.subset (ContinuationStrip.atUpper w t))
local notation "markedAt" P:max Q:max x:max y:max w:max l:max =>
  FixedContinuationChain.Compact.Represents Low High (endKey P (Subtype.val y))
    (endKey Q (Subtype.val x)) (cl w) l
local notation "closedEven" h₀:max h₁:max =>
  (∀ z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker,
    Even (compactMaslov Low High h₀ h₁ z))


open JainFirst.Unconditional.CompactBasedHomotopies
  JainFirst.Unconditional.CompactHomotopyEquationPassage
  JainFirst.Unconditional.FixedContinuationFiniteness
  JainFirst.Unconditional.ContinuationChordMatching

open CategoryTheory

local notation "Form" => sphereProductForm (Dart E)
local notation "Neck" => Ici (0 : ℝ)
local notation "closedCl" => ↥(PolygonClass (TopCat.of Target) labels)
local notation "paths" => (fun t : Neck ↦ R.datum t.val)
local notation "counted" => (fun (t : Neck) (x y : R.Outer) (v : Relative R t.val x y) ↦
  MeasuredAt R x y v (-1))
local notation "steps" => TorusHomotopy.Level paths counted
local notation "records" x:max y:max => Represents Low High
  (endKey R.base (Subtype.val y)) (endKey R.base (Subtype.val x))

variable [Nonempty (Dart E)]

open JainFirst.Unconditional.MovingTotalHomotopy

local notation "SqClass" => ↥(PolygonClass (TopCat.of Target) (stripLabels R.lower R.upper))
local notation "orbits" => (fun i o : R.Outer ↦ SplitProduct.IsolatedStrip i o)
local notation "differential" f:max =>
  count orbits (fun z ↦ f (CompactChainMaps.rep z).val.polygonClass)
local notation "homotopy" f:max =>
  count (Minus R) (fun z ↦ f z.2.val.polygonClass)
variable {k : Type} [Field k]

variable (R) in
def SmallCurvature : Prop :=
  (∀ t : Neck, IntegrableOn
    (fun z ↦ ⨆ x, |(R.datum t.val).curvature z x|) Floer.openStrip) ∧
  BddAbove (Set.range (fun t : Neck ↦ ∫ z in Floer.openStrip,
    ⨆ x, |(R.datum t.val).curvature z x|)) ∧
  (⨆ t : Neck, ∫ z in Floer.openStrip, ⨆ x, |(R.datum t.val).curvature z x|) < Real.pi

variable (R) in
def Crossing (f : SqClass → k) : Prop :=
  ∀ [∀ i o, Fintype (orbits i o)] (i o : R.Outer), (differential f) o i ≠ 0 →
    ∃ q : SplitProduct.IsolatedStrip i o, q.val.energy = Real.pi

variable (R) in
def CycleFree (f : SqClass → k) : Prop :=
  ∀ [Fintype R.Outer] [∀ i o, Fintype (orbits i o)] [∀ i o, Fintype (Minus R i o)]
    (x : R.Outer), ¬ Relation.TransGen (fun u v ↦
      ((differential f) * (homotopy f) + (homotopy f) * (differential f)) v u ≠ 0) x x

theorem cycle_free [SimplyConnectedSpace Target]
    (H : Readings R δ) (hs : Supplied R δ) (f : SqClass → k)
    (hc : SmallCurvature R) (hd : Crossing R f) : CycleFree R f := by
  intro _ _ _
  refine TorusHomotopy.compact_error_acyclic hND (differential f) (homotopy f)
    paths counted (fun t ↦ selectedCompactRelativeData_ends R.forward R.reverse
      R.bf R.br R.c t.property) hc.1 hc.2.1 hc.2.2 hd ?_ (closed_word H hs)
  intro x y he
  have hn : Nonempty (Minus R x y) := by
    by_contra hn
    have : IsEmpty (Minus R x y) := not_nonempty_iff.mp hn
    exact he (Finset.sum_eq_zero fun j _ ↦ isEmptyElim j)
  obtain ⟨⟨t,v,ht,hv⟩⟩ := hn
  exact ⟨⟨t,ht.le⟩,v,ht,hv⟩


end JainFirst.Unconditional.SelectedTorusError
