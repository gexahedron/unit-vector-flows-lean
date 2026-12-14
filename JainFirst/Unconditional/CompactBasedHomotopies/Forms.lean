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

public import JainFirst.Validation.OriginalCompactFiniteHeldActualCollars

public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits

/-! Describe the finite-neck limits by the original unbroken strip or a single signed breaking. -/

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

local instance basedFormsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

variable (R) in
/-- The measured marks for original autonomous strips, retaining the parametrization. -/
def OrbitMarks (P : StripData Form) : Prop :=
  ∀ (x y : chord P) (v : sol (aut P) x y),
    ∃ k : ℤ, markedAt P P x y v k ∧ 0 ≤ k ∧ (k = 0 → v.energy = 0) ∧
      (k = 1 → (stripOfAutonomous (x := x) (y := y) v).Nonstationary)

def Intact (u : ∀ n, Relative R (T n) i o) (σ : ℕ → ℕ) (t : ℝ) (q : ℤ) : Prop :=
  ∃ w : Relative R t i o, MeasuredAt R i o w q ∧
    Tendsto (fun m ↦ (u (σ m)).map) atTop (𝓝 w.map)

def TwoParts (u : ∀ n, Relative R (T n) i o) (σ : ℕ → ℕ) (b : Bool)
    {t : ℝ} {x y : R.Outer} (w : Relative R t x y)
    {s r : R.Outer} (v : Strip R.base s r) : Prop :=
  MeasuredAt R x y w (-1) ∧ MeasuredAt R s r v.toContinuation 1 ∧ v.Nonstationary ∧
  ∃ l : ℕ → ℝ, Tendsto l atTop (if b then atTop else atBot) ∧
    SmoothReading (I := Iₛ) (fun m ↦ (u (σ m)).map) (fun _ ↦ 0) w.map ∧
    SmoothReading (I := Iₛ) (fun m ↦ (u (σ m)).map) l v.map ∧
    Tendsto (fun m ↦ (u (σ m)).energy) atTop (𝓝 (w.energy + v.toContinuation.energy))

def Broken (u : ∀ n, Relative R (T n) i o) (σ : ℕ → ℕ) (t : ℝ) : Prop :=
  (∃ (x : R.Outer) (w : Relative R t i x) (v : Strip R.base x o), TwoParts u σ false w v) ∨
  (∃ (x : R.Outer) (w : Relative R t x o) (v : Strip R.base i x), TwoParts u σ true w v)

theorem intact_of_paths {σ : ℕ → ℕ} (x y : R.Outer) (w : Relative R t x y)
    {q : ℤ} (h : MeasuredAt R x y w q) (hi : x.val = i.val) (ho : y.val = o.val)
    (hw : Tendsto (fun m ↦ (u (σ m)).map) atTop (𝓝 w.map)) : Intact u σ t q := by
  have hx : x = i := Subtype.ext hi
  have hy : y = o := Subtype.ext ho
  subst x y
  exact ⟨w,h,hw⟩

theorem broken_of_paths {σ : ℕ → ℕ} (x y : R.Outer) (w : Relative R t x y)
    (s r : R.Outer) (v : sol (aut R.base) s r)
    (hm : MeasuredAt R x y w (-1)) (ha : MeasuredAt R s r v 1)
    (hn : (stripOfAutonomous (x := s) (y := r) v).Nonstationary)
    (b : Bool) (l : ℕ → ℝ) (hl : Tendsto l atTop (if b then atTop else atBot))
    (hf : SmoothReading (I := Iₛ) (fun m ↦ (u (σ m)).map) (fun _ ↦ 0) w.map)
    (hg : SmoothReading (I := Iₛ) (fun m ↦ (u (σ m)).map) l v.map)
    (he : Tendsto (fun m ↦ (u (σ m)).energy) atTop (𝓝 (w.energy + v.energy)))
    (hp : if b then y.val = o.val ∧ x.val = r.val ∧ s.val = i.val
      else r.val = o.val ∧ s.val = y.val ∧ x.val = i.val) : Broken u σ t := by
  cases b
  · change r.val = o.val ∧ s.val = y.val ∧ x.val = i.val at hp
    have hr : r = o := Subtype.ext hp.1
    have hs : s = y := Subtype.ext hp.2.1
    have hx : x = i := Subtype.ext hp.2.2
    subst r s x
    exact .inl ⟨y,w,stripOfAutonomous v,hm,ha,hn,l,hl,hf,hg,he⟩
  change y.val = o.val ∧ x.val = r.val ∧ s.val = i.val at hp
  have hy : y = o := Subtype.ext hp.1
  have hx : x = r := Subtype.ext hp.2.1
  have hs : s = i := Subtype.ext hp.2.2
  subst y r s
  exact .inr ⟨x,w,stripOfAutonomous v,hm,ha,hn,l,hl,hf,hg,he⟩


end JainFirst.Unconditional.CompactBasedHomotopies
