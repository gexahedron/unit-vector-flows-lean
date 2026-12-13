module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.MovingChainMaps.Chart
public import JainFirst.Unconditional.MovingTotalHomotopy.Near
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Retain the original Fredholm chart while varying the index-one solution on a fixed parameter fibre. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactChainMaps

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis JainFirst.Pairwise
  ContinuationData ContinuationEndJets ContinuationNearbyCoordinates
  ContinuationPreglueResidual ContinuationBreakingFrames
  CompactCompositionError CompactCompositionInverse CompactEndInverse
  RelativeParameterRegularity RelativeContinuationFredholm RelativeIdentityRegularity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4096
set_option Elab.async false

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

open FixedContinuationChain.Compact ContinuationActualIndex.CompactEndGauge
  FixedContinuationFiniteness FixedContinuationFiniteness.CompactDebit
  FixedContinuationEnergy ContinuationChordEnds ContinuationChordMatching
  ContinuationEndWindowPassage Extraction.SmallEnergy ContinuationCentralEquationPassage
  EquationPassage ContinuationRemovable JainFirst.StripCompactness
  FixedContinuationInverse MeasureTheory
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {F : CompactContinuationFamily (E := E) Pm Pp} {p : HilbertParameters}

local notation "Ends" => (fun b : Bool ↦ if b then Pp else Pm)
local notation "Sol" i:max o:max => ContinuationStrip (F.family.data p)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (i).val (o).val
local notation "At" u:max k:max => AtIndex (Z := Z) (family := F.family) (a := p) low high δ u k

local instance ccFibreFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open MovingEndInverse MovingChainMaps ContinuationLimitUniqueness

local notation "In" => HamiltonianChord Pp L₀ L₁
local notation "Out" => HamiltonianChord Pm L₀ L₁
local notation "K₀" => Rigid (Z := Z) low high F p δ L₀ L₁
local notation "Brk" => Breaks (fun i o : In ↦ SplitProduct.IsolatedStrip i o)
  (fun i o : Out ↦ SplitProduct.IsolatedStrip i o) K₀

local notation "traceOf" iv:max ov:max xv:max yv:max => Trace (F := F) (p := p)
  (i := iv) (o := ov) (x := xv) (y := yv)

local notation "seen" iv:max ov:max => Visits (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)

open ContinuationLocalFullness MovingTotalHomotopy ContinuationNativeClassLocalConstancy
local notation "carrier" i:max o:max => NativeFibre F.family p
  (fun _ ↦ L₀) (fun _ ↦ L₁) (Subtype.val i) (Subtype.val o)

def fixed_point (F : CompactContinuationFamily (E := E) Pm Pp)
    (p : HilbertParameters) (i : HamiltonianChord Pp L₀ L₁) (o : HamiltonianChord Pm L₀ L₁)
    (u : ContinuationStrip (F.family.data p) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val) :
    NativeFibre F.family p (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val := ⟨u.map,u,rfl⟩

def fixed_locus (low high : BraneData IX X)
    (F : CompactContinuationFamily (E := E) Pm Pp) (p : HilbertParameters) (δ : ℝ)
    (i : HamiltonianChord Pp L₀ L₁) (o : HamiltonianChord Pm L₀ L₁) :
    Set (NativeFibre F.family p (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val) :=
  {z | ∃ u : ContinuationStrip (F.family.data p) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val,
    AtIndex (Z := Z) (family := F.family) (a := p) low high δ u 1 ∧ fixed_point F p i o u = z}

local notation "cpt" i:max o:max => fixed_point F p i o
local notation "ones" i:max o:max => fixed_locus (Z := Z) low high F p δ i o

theorem fixed_real (i : In) (o : Out) :
    JainFirst.Topology.ProperRay.LocallyReal (ones i o) := by
  apply RelativeHomotopyChartCover.OriginalZeroChart.real_open_locus
  rintro _ ⟨u,⟨C,x,hG,hx,hcore,hm,hz,hf,hs,hi,hk⟩,rfl⟩
  let z := (cpt i o) u
  refine ⟨exists_realCoordinate_of_retainedIndexOne (Z := Z) (δ := δ)
    (lowerBrane := fun _ ↦ low) (upperBrane := fun _ ↦ high) z
    ⟨C,x,hx,hcore,hm,hz,hf,hi.trans hk,hs,hi⟩,?_⟩
  filter_upwards [in_same_chart C z x hx hcore hm hz hf hs hi] with y hy
  obtain ⟨v,hv⟩ := y.property
  obtain ⟨q,hq,hco,hmap,hzero,hfr,hsu,hin⟩ := hy
  exact ⟨v,⟨C,q,hG,hq,hco,hmap.trans hv.symm,hzero,hfr,hsu,hin,hk⟩,Subtype.ext hv⟩

theorem fixed_countable (i : In) (o : Out) :
    SecondCountableTopology (carrier i o) := by
  let : LocallyCompactSpace ChordInterval := isClosed_Icc.locallyCompactSpace
  let : SecondCountableTopology C(Sq, X) := ContinuousMap.instSecondCountableTopology
  infer_instance


end JainFirst.Unconditional.CompactChainMaps
