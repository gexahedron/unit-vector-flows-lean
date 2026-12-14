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
public import JainFirst.Unconditional.CompactBasedHomotopies.Subsequence
public import JainFirst.Unconditional.CompactBasedHomotopies.Charts

public import JainFirst.Validation.OriginalCompactFiniteHeldActualCollars

public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits

/-! The index minus one contribution to the homotopy is finite on each pair of full chords. -/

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

local instance basedNegativeFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

abbrev Minus (R : RoundTrip E) (i o : R.Outer) :=
  Σ t : ℝ, {w : Relative R t i o // 0 < t ∧ MeasuredAt R i o w (-1)}

theorem minus_ext {x y : Minus R i o}
    (ht : x.1 = y.1) (hm : x.2.val.map = y.2.val.map) : x = y := by
  obtain ⟨t,⟨v,hv⟩⟩ := x
  obtain ⟨s,⟨w,hw⟩⟩ := y
  change t = s at ht
  subst s
  change v.map = w.map at hm
  have he : v = w := by cases v; cases w; congr
  subst w
  rfl

theorem frozen_tendsto {a : ℕ → FibreAt i o} {z : FibreAt i o}
    (ht : Tendsto (fun m ↦ readTime (a m)) atTop (𝓝 (readTime z)))
    (hm : Tendsto (fun m ↦ readMap (a m)) atTop (𝓝 (readMap z))) :
    Tendsto a atTop (𝓝 z) := by
  refine tendsto_subtype_rng.2 (tendsto_subtype_rng.2 ?_)
  have hc : Tendsto (fun n ↦ (a n).val.val.1.2) atTop (𝓝 z.val.val.1.2) := by
    have hc : z.val.val.1.2 = R.c := z.property
    rw [hc]
    exact tendsto_const_nhds.congr (fun n ↦ (a n).property.symm)
  exact (ht.prodMk_nhds hc).prodMk_nhds hm

theorem minus_finite [Nonempty (Dart E)] [SimplyConnectedSpace Target]
    (H : Readings R δ) (i o : R.Outer) : Finite (Minus R i o) := by
  let x (p : Minus R i o) := (frozen i o) p.1 p.2.val
  have hx : Injective x := fun _ _ he ↦
    minus_ext (congrArg (fun z : FibreAt i o ↦ readTime z) he)
      (congrArg (fun z : FibreAt i o ↦ readMap z) he)
  by_contra hf
  let _ : Infinite (Minus R i o) := ⟨hf⟩
  let f : ℕ ↪ Minus R i o := Infinite.natEmbedding _
  obtain ⟨σ,hseq,hlim⟩ := compact_subsequence H (T := fun n ↦ (f n).1) (i := i) (o := o)
    (fun n ↦ (f n).2.property.1.le) (fun n ↦ (f n).2.val) (by decide : (-1 : ℤ) ≤ 0)
    (fun n ↦ (f n).2.property.2)
  rcases hlim with ⟨t,ht,hl,v,hv,hm⟩|⟨he,_⟩
  · have hc : Tendsto (fun n ↦ x (f (σ n))) atTop (𝓝 ((frozen i o) t v)) :=
      frozen_tendsto (R := R) (i := i) (o := o) hl hm
    have eq := hc.eventually (negative_isolated H.calibrated.low H.calibrated.high
      H.base H.regular ht v hv)
    obtain ⟨j,hj⟩ := eq.exists
    obtain ⟨k,hk,hjk⟩ := (eq.and (eventually_gt_atTop j)).exists
    exact hjk.ne (hseq.injective (f.injective (hx (hj.trans hk.symm))))
  exact (by decide : (-1 : ℤ) ≠ 0) he


end JainFirst.Unconditional.CompactBasedHomotopies
