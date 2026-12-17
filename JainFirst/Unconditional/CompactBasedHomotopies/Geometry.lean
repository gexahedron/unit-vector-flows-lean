module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactBasedHomotopies.Window
public import JainFirst.Unconditional.CompactRelativeLevels.Uniform
public import JainFirst.Unconditional.MovingEndInverse.Unpack
public import JainFirst.Unconditional.MovingEndInverse.Recorded
public import JainFirst.Unconditional.MovingEndInverse.Regions
public import JainFirst.Unconditional.MovingEndInverse.Between
public import JainFirst.Unconditional.MovingEndInverse.Constant
public import JainFirst.Unconditional.MovingTotalHomotopy.Reads
public import JainFirst.Unconditional.CompactBasedHomotopies.Fill
public import JainFirst.Unconditional.CompactBasedHomotopies.Away
public import JainFirst.Unconditional.CompactBasedHomotopies.Joined
public import JainFirst.Unconditional.CompactBasedHomotopies.Energy
public import JainFirst.Unconditional.CompactBasedHomotopies.Compare
public import JainFirst.Unconditional.CompactBasedHomotopies.Smooth
public import JainFirst.Unconditional.CompactBasedHomotopies.Forms
public import JainFirst.Unconditional.CompactBasedHomotopies.Negative
public import JainFirst.Unconditional.CompactBasedHomotopies.Weight
public import JainFirst.Unconditional.MovingTotalHomotopy.Ends
public import JainFirst.Unconditional.MovingTotalHomotopy.Evaluate
public import JainFirst.Unconditional.MovingTotalHomotopy.Small
public import JainFirst.Unconditional.CompactBasedHomotopies.Visits
public import JainFirst.Unconditional.CompactChainMaps.Counts

public import JainFirst.Validation.OriginalCompactFiniteHeldActualCollars

public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
import all JainFirst.Floer.StripTopologyCore

/-! Identify the end regimes and indices on every clock of the very same round trip. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactBasedHomotopies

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

local instance basedGeometryFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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


open JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
open TopologicalSpace

local notation "Fam" => (fun b : Param ↦
  selectedCompactRelativeData R.forward R.reverse R.bf R.br (Prod.fst b) (Prod.snd b))
local notation "Lo" => (fun (_ : Param) (_ : ChordInterval) ↦ R.lower)
local notation "Hi" => (fun (_ : Param) (_ : ChordInterval) ↦ R.upper)
local notation "FibreAt" i:max o:max => NativeAt (nativeParameter Fam Lo Hi
  (Subtype.val i) (Subtype.val o)) R.c
local notation "readTime" z:max => Prod.fst (Prod.fst (Subtype.val (Subtype.val z)))
local notation "readMap" z:max => Prod.snd (Subtype.val (Subtype.val z))
local notation "atPoint" i:max o:max => nativePoint Fam Lo Hi (Subtype.val i) (Subtype.val o)
local notation "frozen" i:max o:max => point (R := R) i o
local notation "zerosAt" i:max o:max => zeroLocus (R := R) i o
local notation "posZeros" i:max o:max => positiveZeroLocus (R := R) i o

open CompactHomotopyEquationPassage CompactRelativeLevels MovingHomotopyLevels
  ContinuationCentralEquationPassage ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationChordEnds ContinuationRemovable ContinuationChordMatching ContinuationHomotopySmallEnergy
  CompactHomotopySmallEnergy EquationPassage MovingEndInverse StripCompactness

local notation "Form" => sphereProductForm (Dart E)
local notation "Level" => Layer Form
local notation "Root" => (fun n : ℕ ↦ R.lower)
local notation "dataAt" T:max => (fun n : ℕ ↦ R.datum ((T) n))
local notation "endP" b:max => (if b then R.middle else R.base)
local notation "chord" P:max => HamiltonianChord P R.lower R.upper
local notation "sol" A:max i:max o:max => ContinuationStrip A (fun _ ↦ R.lower)
  (fun _ ↦ R.upper) (Subtype.val i) (Subtype.val o)
local notation "full" A:max B:max C:max =>
  LimitLevelsComplete A (fun _ ↦ R.lower) (fun _ ↦ R.upper) B C
    R.lower R.upper R.lower R.upper
local notation "centre" T:max i:max o:max =>
  CompactRelativeLevels.AtCentre R.forward R.reverse R.bf R.br R.c
    (T := T) (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o) (L := R.lower) (U := R.upper)
local notation "recAt" T:max i:max o:max => Recorded («D» := dataAt T)
  (low := fun _ _ ↦ R.lower) (U := R.upper) (i := Subtype.val i) (o := Subtype.val o)
local notation "seenAt" T:max i:max o:max => Seen («D» := dataAt T) (low := fun _ _ ↦ R.lower)
  (U := R.upper) (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)
local notation "profileAt" T:max i:max o:max => Profile («D» := dataAt T) (low := fun _ _ ↦ R.lower)
  (U := R.upper) (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)
local notation "legF" => R.forward.family.data R.bf
local notation "legR" => R.reverse.family.data R.br

variable {T : ℕ → ℝ} {i o : R.Outer}

local notation "massAt" T:max i:max o:max => mass («D» := dataAt T) (low := fun _ _ ↦ R.lower)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o) (U := R.upper)
local notation "extraAt" T:max i:max o:max =>
  CompactRelativeLevels.Additional R.forward R.reverse R.bf R.br R.c
    (T := T) (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o) (L := R.lower) (U := R.upper)
local notation "levels" T:max i:max o:max =>
  CompactRelativeLevels.CompactLevels R.forward R.reverse R.bf R.br R.c
    (T := T) (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o) (L := R.lower) (U := R.upper)
local notation "pass" d:max => AllPassages R.forward R.reverse R.bf R.br R.c R.lower R.upper d
local notation "nearAt" T:max i:max o:max => NearBetween («D» := dataAt T) (low := fun _ _ ↦ R.lower)
  (U := R.upper) (input := Subtype.val i) (output := Subtype.val o)
local notation "aut" P:max => Floer.ContinuationData.ofStripData P

open JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection

variable {d K χ t : ℝ} {N n : ℕ}
  {u : ∀ n, Relative R (T n) i o}

local notation "centralTime" => (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ))
local notation "end0" N:max => (fun _ : Unit ⊕ Fin N ↦ R.base)
local notation "short" N:max t:max => (Sum.elim (fun _ : Unit ↦ R.datum t)
  (fun _ : Fin N ↦ Floer.ContinuationData.ofStripData R.base))
local notation "clock" e:max => (longDatum R.forward R.reverse R.bf R.br e)
local notation "B₋" e:max => (outputDatum R.base R.middle e)
local notation "B₊" e:max => (inputDatum R.base R.middle e)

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

local notation "smallF" N:max => Extra centralTime ((extraAt T i o) u d K χ) N
local notation "largeF" N:max => Extra (transition T) ((extraAt T i o) u d K χ) N
local notation "smallY" F:max t:max => Display u d K (Extra.seq F) (Extra.all F)
  (short _ t) (end0 _) (end0 _)
local notation "largeY" F:max e:max => Display u d K (Extra.seq F) (Extra.all F)
  (clock e) (B₋ e) (B₊ e)
local notation "baseMark" Y:max j:max l:max =>
  MeasuredAt R (Display.inp Y j) (Display.out Y j) (Display.W Y j) l
local notation "longMark" Y:max e:max j:max l:max =>
  markedAt ((B₋ e) j) ((B₊ e) j) (Display.inp Y j) (Display.out Y j) (Display.W Y j) l

open JainFirst.Unconditional.ContinuationLimitUniqueness

local instance basedGeometryJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

local notation "leftAt" w:max k:max => AtIndex (Z := Jet) (family := R.forward.family)
  (a := R.bf) Low High δ w k
local notation "rightAt" w:max k:max => AtIndex (Z := Jet) (family := R.reverse.family)
  (a := R.br) Low High δ w k

open CategoryTheory
local notation "SqClass" => ↥(PolygonClass (TopCat.of Target) (stripLabels R.lower R.upper))
local notation "readClock" i:max o:max => (fun z : FibreAt i o ↦ readTime z)
local notation "readSquare" i:max o:max => (fun z : FibreAt i o ↦ readMap z)

open JainFirst.Unconditional.MovingTotalHomotopy

local notation "orbits" => (fun i o : R.Outer ↦ SplitProduct.IsolatedStrip i o)
local notation "minus" => Minus R
local notation "back" => R.RigidLeft Jet δ
local notation "forth" => R.RigidRight Jet δ
local notation "four" => Ends orbits forth back minus
local notation "paired" i:max o:max => Σ x : R.Middle, back x o × forth i x
local notation "outputEnd" i:max o:max => Σ x : R.Outer, minus i x × orbits x o
local notation "inputEnd" i:max o:max => Σ x : R.Outer, minus x o × orbits i x
local notation "positiveAt" i:max o:max => ↥(posZeros i o)
local notation "endSeen" i:max o:max => Visits (R := R) (δ := δ) (i := i) (o := o)

open JainFirst.Unconditional.CompactChainMaps
open JainFirst.Unconditional.ContinuationChordMatching

local notation "Trans" => Transverse Low High R.base

theorem full_geometry (hs : Supplied R δ) (ht : Trans) : CompleteAt R := by
  have ha := frame_data hs ht
  have hb := frame_data (supplied_swap hs ht) R.transverse.nondegenerate
  have hf := complete_member R.forward R.bf ha
  have hr := complete_member R.reverse R.br hb
  obtain ⟨hb₀,hb₁,hv,hw,hl,hh,hm,hp,fm,fp⟩ := ha
  let _ := hv.1
  let _ := hw.1
  refine ⟨⟨Low,hv.1,hb₀,compact_carrier hv,hv.2.1,hl⟩,
    ⟨High,hw.1,hb₁,compact_carrier hw,hw.2.1,hh⟩,fm,fp,?_,hf,hr,?_⟩
  · intro t h
    exact finite_held_limitLevelsComplete R.forward R.reverse R.bf R.br R.c h
      (L₀ := Low) (L₁ := High) (Or.inr ⟨inferInstance,hm⟩)
      hv.2.2.isClosed hw.2.2.isClosed hl hh
  intro b
  cases b
  · exact complete_end hv hw hl hh hm
  exact complete_end hv hw hl hh hp

theorem actual_marks [Nonempty (Dart E)] (hs : Supplied R δ) (hr : EndRegular R δ) :
    OrbitMarks R R.base := by
  intro x y u
  let v := stripOfAutonomous (x := x) (y := y) u
  obtain ⟨k,hk,hp,hz,ho⟩ := regular_measure hs hr v
  refine ⟨k,hk,hp,fun h ↦ ?_,ho⟩
  have he : v.toContinuation = u := by cases u; rfl
  rw [← he,strip_toContinuation_energy]
  exact hz h

theorem selected_marks (hs : Simultaneous R δ) : ClockMarks R δ := by
  constructor
  · intro x y u
    obtain ⟨k,h,hk,_⟩ := index_reading (indexed_of_direction hs.1) (i := x) (o := y) u
    exact ⟨k,h,hk⟩
  intro x y v
  obtain ⟨k,h,hk,_⟩ := index_reading (indexed_of_direction hs.2) (i := x) (o := y) v
  exact ⟨k,h,hk⟩

theorem calibrated [SimplyConnectedSpace Target]
    (hs : Supplied R δ) (ht : Trans)
    (hCal : Calibrated Low) (ch : Calibrated High) (el : EvenWinding Low) (eh : EvenWinding High) :
    Calibrations R δ := by
  obtain ⟨_,_,hl,hh,_⟩ := frame_data hs ht
  refine ⟨hl,hh,hCal,ch,?_,end_jets hs.2.2.1.1,end_jets hs.2.2.2.1⟩
  exact compact_even Low High (Classical.arbitrary Target) hl hh el eh


end JainFirst.Unconditional.CompactBasedHomotopies
