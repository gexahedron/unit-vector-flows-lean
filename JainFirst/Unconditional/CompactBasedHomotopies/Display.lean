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

public import JainFirst.Validation.OriginalCompactFiniteHeldActualCollars

public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits

/-! Keep the full chord paths, original strips and punctured profiles on one ordered sequence. -/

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

local instance basedDisplayFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

/-- The order on the clocks need not agree with the order on the tags. -/
structure Display (u : ∀ n, Relative R (T n) i o) (d K : ℝ)
    {ι : Type} (σ : ℕ → ℕ) (a : ι → ℕ → ℝ)
    (A : ι → Floer.ContinuationData Form) (B C : ι → StripData Form) where
  out : ∀ j, HamiltonianChord (B j) R.lower R.upper
  inp : ∀ j, HamiltonianChord (C j) R.lower R.upper
  W : ∀ j, ContinuationStrip (A j) (fun _ ↦ R.lower) (fun _ ↦ R.upper)
    (inp j).val (out j).val
  Z : ι → Finset (ℝ × ℝ)
  v : ι → (ℝ × ℝ) → (Dart E → UnitSphere)
  profile : ∀ j, (profileAt T i o) u univ d K σ (a j) (A j) (fun _ ↦ R.lower) (Z j) (v j)
  off : ∀ j z, z ∈ Floer.closedStrip \ (Z j : Set (ℝ × ℝ)) → stripMap (W j).map z = v j z
  seen : ∀ j, (seenAt T i o) u σ (a j) (Z j) (W j)

variable {ι : Type} {d K χ : ℝ} {σ : ℕ → ℕ} {a : ι → ℕ → ℝ}
  {A : ι → Floer.ContinuationData (sphereProductForm (Dart E))}
  {B C : ι → StripData (sphereProductForm (Dart E))}
  {u : ∀ n, Relative R (T n) i o}

theorem display_exists (g : CompleteAt R) (hK : ∀ n, (u n).energy ≤ K)
    (hL : ∀ j, full (A j) (B j) (C j))
    (h : ∀ j, (centre T i o) u d K σ (a j) (A j)) :
    Nonempty (Display u d K σ a A B C) := by
  choose Z v hp using fun j ↦ (h j).2
  choose y x w he hs using fun j ↦ fill g (T := T) (i := i) (o := o) u hK
    (hL j) (h j).1 (hp j)
  exact ⟨⟨y,x,w,Z,v,hp,he,hs⟩⟩

def Display.layer (Y : Display u d K σ a A B C) (j : ι) : Level :=
  bundle (Y.W j) (fun _ ↦ 0) 0 0

theorem Display.recorded (Y : Display u d K σ a A B C) (j : ι) :
    (recAt T i o) u d σ (a j) (Y.layer j) :=
  ⟨Y.Z j,Y.seen j,(Y.profile j).1.2.2.1⟩

theorem Display.joins (Y : Display u d K σ a A B C)
    (g : CompleteAt R) {n : ℕ} (e : Fin (n+1) ≃ ι)
    (hinc : ∀ m j k, j < k → a (e j) m < a (e k) m)
    (hdiv : ∀ j k, j < k → Tendsto (fun m ↦ a (e k) m - a (e j) m) atTop atTop)
    (hn : (nearAt T i o) u σ (fun j ↦ a (e j)) (paths R))
    (hB : ∀ j, (Y.out j).val ∈ paths R)
    (hC : ∀ j, (Y.inp j).val ∈ paths R) :
    (Y.out (e 0)).val = o.val ∧ (Y.inp (e (Fin.last n))).val = i.val ∧
    ∀ j : Fin n, (Y.inp (e j.castSucc)).val = (Y.out (e j.succ)).val :=
  fits_of_observed u σ (fun j ↦ a (e j)) hinc hdiv (paths_finite g)
    (Or.inl ⟨o,rfl⟩) (Or.inl ⟨i,rfl⟩) hn (fun j ↦ Y.layer (e j))
    (fun j ↦ ⟨hB (e j),hC (e j)⟩) (fun j ↦ (Y.recorded (e j)).observed)


end JainFirst.Unconditional.CompactBasedHomotopies
