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
public import JainFirst.Unconditional.CompactEndCoverage.Coverage
public import JainFirst.Unconditional.MovingTotalHomotopy.TwoSides
public import JainFirst.Unconditional.MovingTotalHomotopy.Value
public import JainFirst.Unconditional.MovingTotalHomotopy.PhaseLimit
public import JainFirst.Unconditional.CompactBasedHomotopies.Narrow
public import JainFirst.Unconditional.CompactBasedHomotopies.Phase

public import JainFirst.Validation.OriginalCompactFiniteHeldActualCollars

public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
import all JainFirst.Floer.StripTopologyCore

/-! The compact phase and the solved length determine every nearby cluster point. -/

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

local instance basedClusterFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance basedClusterJet : ProperSpace Jet := by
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

open JainFirst.Unconditional.CompactEndCoverage
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Unconditional.ContinuationPhaseNormalization
  JainFirst.Unconditional.MovingTotalHomotopy
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

variable {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {W : JainFirst.Unconditional.CompactEndFrames.Family m e δ}
  {P : FixedTest W} {hδ : 0 ≤ δ} {M : ℝ} (Q : CompactEndCoverage.Tail P hδ M)

local notation "endFibre" e:max => FibreAt (Breaking.input e) (Breaking.output e)
local notation "squareAt" e:max => readSquare (Breaking.input e) (Breaking.output e)
local notation "clockAt" e:max => readClock (Breaking.input e) (Breaking.output e)

theorem unique_end (hl : IsCompact R.lower) (hu : IsCompact R.upper) (hw : BaseWeight R δ)
    {g : ℝ → endFibre e} (hg : OnEnd Q g) :
    UniqueCluster (posZeros e.input e.output) g := by
  obtain ⟨ε,hε,hcap⟩ := capture_nearby Q hl hu hw
  have ht := end_time Q hg
  have hf := end_tracks Q hg
  have hm := end_close Q hg
  apply unique_cluster_of_sequences
  intro l hL z hA ha
  have htime := approach_time (frozen_time_continuous (R := R) e.input e.output) ht hL ha
  have hdist := approach_distance (frozen_map_continuous (R := R) e.input e.output) hf hL ha
  have hd : Tendsto (fun n ↦ dist (readMap (z n)) (e.preglue m (l n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle _ (readMap (g (l n))) _) ?_
    simpa only [zero_add,Function.comp_apply] using hdist.add (hm.comp hL)
  have hphase := end_phase Q hg hL ha
  have hlen := (tendsto_iff_dist_tendsto_zero.mp htime).eventually
    (gt_mem_nhds (lt_min zero_lt_one Q.η_pos))
  filter_upwards [hlen,hL.eventually hg,hL.eventually hcap,hphase,
    hd.eventually (gt_mem_nhds hε)] with n hn hR hs hΦ hnear
  obtain ⟨h,ht',hg'⟩ := hR
  obtain ⟨t,v,hv⟩ := point_of_frozen (R := R) (i := e.input) (o := e.output) (z n)
  rw [Real.dist_eq,comp_apply,hv.symm] at hn
  rw [hv.symm] at hnear hΦ
  have he := hs h v hn hnear hΦ
  rw [← hv]
  exact frozen_ext (R := R) (i := e.input) (o := e.output)
    (ht'.trans he.1).symm (hg'.trans he.2).symm

theorem end_continuous [Nonempty (Dart E)] [SimplyConnectedSpace Target]
    (H : Readings R δ) (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    {g : ℝ → endFibre e} (hg : OnEnd Q g)
    (hz : ∀ᶠ l in atTop, g l ∈ (posZeros e.input e.output)) :
    ∀ᶠ l in atTop, ContinuousAt g l := by
  have ht : 0 < e.length := by
    cases e with
    | neg t ht _ _ _ _ _ => exact ht
    | pos t ht _ _ _ _ _ => exact ht
  obtain ⟨ε,hε,hex⟩ := local_extraction H e.input e.output
  have hc := unique_end Q hl hu H.base hg
  have hcap : ∀ᶠ l in atTop, ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 l) →
      ∀ z ∈ (posZeros e.input e.output), Tendsto (g ∘ t) atTop (𝓝 z) → z = g l :=
    hc.mono fun _ h t ht z hA hT ↦ h z hA ⟨t,ht,hT⟩
  have hf := end_tracks Q hg
  unfold MovingTotalHomotopy.Follows at hf
  split at hf
  · exact finite_time_continuous ht hε hex continuous_const continuous_id hf hz (end_time Q hg) hcap
  exact finite_time_continuous ht hε hex continuous_id.neg continuous_const hf hz (end_time Q hg) hcap


end JainFirst.Unconditional.CompactBasedHomotopies
