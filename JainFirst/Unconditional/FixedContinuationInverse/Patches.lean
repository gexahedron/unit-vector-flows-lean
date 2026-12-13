module
public import JainFirst.Unconditional.FixedContinuationInverse.Regular
public import JainFirst.Unconditional.FixedContinuationInverse.CompactMember
public import JainFirst.Unconditional.FixedContinuationInverse.CompactOrbit
public import JainFirst.Unconditional.FixedContinuationInverse.Compact

public import JainFirst.Unconditional.CompactCompositionInverse.Weights

/-! The retained spectral gaps and rate witnesses supply the stationary and translating patches. -/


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

local instance fixedOrbitFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance fixedOrbitDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance fixedOrbitDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance fixedOrbitJetProper : ProperSpace Jet := by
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

local instance fixedOrbitOneJetProper : ProperSpace OneJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ OneFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] OneFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ OneJet

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.ContinuationActualIndexAttachment
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.RelativeIdentityRegularity
  JainFirst.Native.Slice.Block

local instance fixedOrbitMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional

variable (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  [low.model.Boundaryless] [high.model.Boundaryless]
  [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
  (hLow : low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate) (hHigh : high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
  (hl : low.support = L₀) (hh : high.support = L₁)
  {P N : StripData (sphereProductForm (Dart E))}
  (K : CompactContinuationFamily (E := E) N P)
  (hp : Weights P low high L₀ L₁ δ) (hn : Weights N low high L₀ L₁ δ)

include hp in
theorem rate_zero (hδ : 0 ≤ δ) : EndpointRateSupplier P L₀ L₁ 0 := by
  intro K out s₀ hExact lower upper i o hl hh w g he
  obtain ⟨r,h,h',hj⟩ := hp.2 out hExact hl hh w g he
  exact ⟨r,h,hδ.trans_lt h',hj⟩

include hp in
theorem orbit_jets {i o : HamiltonianChord P L₀ L₁} (u : Strip P i o) :
    ContinuationStripFullEndJets u.toContinuation δ := by
  obtain ⟨rp,hrp,hδp,hPos⟩ := hp.2 false (s₀ := 0)
    (ofStripData_exactOnStripData P _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    u.toContinuation i rfl
  obtain ⟨rn,hrn,hδn,hNeg⟩ := hp.2 true (s₀ := 0)
    (ofStripData_exactOnStripData P _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    u.toContinuation o rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hPos,hNeg,
    continuationGlobalClosedStripJets_of_twoEnds u.toContinuation
      i.property.2.2.1 o.property.2.2.1 hrp hrn hPos hNeg⟩

def OrbitOne (hl : low.support = L₀) (hh : high.support = L₁)
    {i o : HamiltonianChord P L₀ L₁} (u : Strip P i o) : Prop :=
  Represents low high (endKey P o.val) (endKey P i.val)
    (signedSquareClass (stripLabels low.support high.support) false true u.map
      (fun t ↦ hl.symm.subset (u.atLower t))
      (fun t ↦ hh.symm.subset (u.atUpper t))) 1

include hLow hHigh hp in
theorem compact_orbit [Nonempty (Dart E)] {i o : HamiltonianChord P L₀ L₁} (u : Strip P i o)
    (hN : u.Nonstationary) (hreg : ActualStripStateRegular low high δ u)
    (hi : OrbitOne low high hl hh u) :
    RegularOrbit J δ low high u := by
  obtain ⟨gp,hgp,hsp⟩ := hp.1 i
  obtain ⟨gm,hgm,hsm⟩ := hp.1 o
  exact fixed_compact_orbit low high hLow hHigh hl hh u hgp hgm hsp hsm
    hN (orbit_jets low high hp u) hreg hi

include hl hh in
theorem compact_collar (a : HilbertParameters) :
    fixedEnd (K.family.data a) N (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) low high false ∧
    fixedEnd (K.family.data a) P (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) low high true := by
  refine ⟨⟨1,fun t ht ↦ ⟨hl.symm,hh.symm,rfl,rfl,?_⟩⟩,
    ⟨1,fun t ht ↦ ⟨hl.symm,hh.symm,rfl,rfl,?_⟩⟩⟩
  · intro r y
    change t < -1 at ht
    have hm : t ∈ Iic (0:ℝ) := show t ≤ 0 by linarith
    have hk := K.family.exact_negative a
    exact ⟨hk.complexStructure t hm r y,hk.hamiltonian t hm r y⟩
  · intro r y
    change 1 < t at ht
    have hk := K.family.exact_positive a
    exact ⟨hk.complexStructure t ht.le r y,hk.hamiltonian t ht.le r y⟩

end JainFirst.Unconditional.FixedContinuationInverse
