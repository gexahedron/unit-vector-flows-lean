module
public import JainFirst.Unconditional.FixedContinuationInverse.CompactMember
public import JainFirst.Unconditional.FixedContinuationInverse.CompactOrbit
public import JainFirst.Unconditional.FixedContinuationInverse.Compact

public import JainFirst.Unconditional.CompactCompositionInverse.Weights

/-! The selected weight controls the full set of rigid members on one residual set. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance fixedCompactFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance fixedCompactDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance fixedCompactDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance fixedCompactJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)



open JainFirst.Native.StripAnalysis JainFirst.NativeInterface
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

variable {δ : ℝ}

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))


open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationPreglueResidual

variable {A B : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}

local notation "OneFeature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)
local notation "OneJet" => (OneFeature × (Point →L[ℝ] OneFeature))

local instance fixedCompactOneJetProper : ProperSpace OneJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ OneFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] OneFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ OneJet

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.RelativeIdentityRegularity
  JainFirst.Native.Slice.Block

local instance fixedCompactMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional

variable (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  [low.model.Boundaryless] [high.model.Boundaryless]
  [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
  (hLow : low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate) (hHigh : high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
  (hl : low.support = L₀) (hh : high.support = L₁)
  {P N : StripData (sphereProductForm (Dart E))}
  (K : CompactContinuationFamily (E := E) N P)
  (hp : Weights P low high L₀ L₁ δ) (hn : Weights N low high L₀ L₁ δ)

def FixedRegular (L₀ L₁ : Set (Dart E → UnitSphere)) (K : CompactContinuationFamily (E := E) N P)
    (δ : ℝ) (a : HilbertParameters) : Prop :=
  ∀ (i : HamiltonianChord P L₀ L₁) (o : HamiltonianChord N L₀ L₁)
    (u : ContinuationStrip (K.family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val),
    AtIndex (Z := OneJet) (family := K.family) (a := a) low high δ u 0 →
      ∃ B : StripLocation J (OneFeature × Fibre) δ u (fun _ ↦ low) (fun _ ↦ high),
        (stripJetOperator 0 B.planes 4 (stripSmoothWeightSpliceSymbol B.coefficient δ)).IsInvertible

include hLow hHigh hl hh hp hn in
theorem residual_fixed_regular [Nonempty (Dart E)]
    [Finite (HamiltonianChord P L₀ L₁)] [Finite (HamiltonianChord N L₀ L₁)] :
    ∀ᶠ a in residual HilbertParameters, FixedRegular low high L₀ L₁ K δ a := by
  unfold FixedRegular
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun o ↦ ?_
  obtain ⟨gp,hgp,hsp⟩ := hp.1 i
  obtain ⟨gn,hgn,hsn⟩ := hn.1 o
  have he : ∀ a (u : ContinuationStrip (K.family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁)
      i.val o.val), ContinuationStripFullEndJets u δ := by
    intro a u
    obtain ⟨rp,hrp,hδp,hJetp⟩ := hp.2 false (s₀ := 1) (K.family.exact_positive a)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u i rfl
    obtain ⟨rn,hrn,hδn,hJetn⟩ := hn.2 true (s₀ := 0) (K.family.exact_negative a)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u o rfl
    exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
      continuationGlobalClosedStripJets_of_twoEnds u i.property.2.2.1
        o.property.2.2.1 hrp hrn hJetp hJetn⟩
  filter_upwards [residual_fixed_rigid low high hLow hHigh K.family hl hh
    i o hgp hgn hsp hsn he] with a ha u
  exact (ha u).2

end JainFirst.Unconditional.FixedContinuationInverse
