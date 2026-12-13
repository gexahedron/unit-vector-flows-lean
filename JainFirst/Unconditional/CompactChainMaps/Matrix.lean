module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Fibre
public import JainFirst.Unconditional.CompactChainMaps.Supply
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! A compact continuation count commutes with the two weighted orbit matrices. -/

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

local instance ccMatrixFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
local notation "cpt" i:max o:max => fixed_point F p i o
local notation "ones" i:max o:max => fixed_locus (Z := Z) low high F p δ i o

open CategoryTheory
local notation "Cl" => ↥(PolygonClass (TopCat.of X) (stripLabels L₀ L₁))
local notation "DIn" => (fun i o : In ↦ SplitProduct.IsolatedStrip i o)
local notation "DOut" => (fun i o : Out ↦ SplitProduct.IsolatedStrip i o)
local notation "atOrbit" f:max => (fun q ↦ f (rep q).val.polygonClass)
local notation "atRigid" f:max => (fun u ↦ f u.val.polygonClass)
local notation "atBoth" f:max => MovingChainMaps.weight DIn DOut K₀
  (atOrbit f) (atOrbit f) (atRigid f)
local notation "sourceOp" f:max => (count DIn (atOrbit f)).mulVecLin
local notation "targetOp" f:max => (count DOut (atOrbit f)).mulVecLin
local notation "memberOp" f:max => (count K₀ (atRigid f)).mulVecLin


variable [Nonempty (Dart E)] [SimplyConnectedSpace (Dart E → UnitSphere)]

theorem breaking_sum
    (d : FrameData low high Pm Pp L₀ L₁)
    (cl : Calibrated low) (ch : Calibrated high)
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hN : EndReadings low high L₀ L₁ Pm δ)
    (hP : EndReadings low high L₀ L₁ Pp δ)
    (el : EvenWinding low) (er : EvenWinding high)
    {hl : low.support = L₀} {hh : high.support = L₁}
    (ho : ReadOrbit low high L₀ L₁ Pm hl hh) (hi : ReadOrbit low high L₀ L₁ Pp hl hh)
    (hR : Rays (Z := Z) low high F p δ L₀ L₁)
    {k : Type} [Field k] [CharP k 2] (f : Cl → k) (hf : ∀ a b, f (a + b) = f a * f b)
    (i : In) (o : Out) [Fintype (Brk i o)] :
    ∑ j : Brk i o, (atBoth f) i o j = 0 := by
  refine fixed_cut d cl ch wn wp hI hN hP el er i o f ((atBoth f) i o) ?_
  intro w hw j
  rcases j with ⟨z,u,q⟩|⟨z,u,q⟩
  · exact output_tail d hI ho hR u q f hf hw
  exact input_tail d hI hi hR u q f hf hw

theorem fixed_matrix
    (d : FrameData low high Pm Pp L₀ L₁)
    (cl : Calibrated low) (ch : Calibrated high)
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hN : EndReadings low high L₀ L₁ Pm δ)
    (hP : EndReadings low high L₀ L₁ Pp δ)
    (el : EvenWinding low) (er : EvenWinding high)
    {hl : low.support = L₀} {hh : high.support = L₁}
    (ho : ReadOrbit low high L₀ L₁ Pm hl hh) (hi : ReadOrbit low high L₀ L₁ Pp hl hh)
    (hR : Rays (Z := Z) low high F p δ L₀ L₁)
    {k : Type} [Field k] [CharP k 2] (f : Cl → k) (hf : ∀ a b, f (a + b) = f a * f b)
    [Fintype In] [Fintype Out]
    [∀ i o, Fintype (DIn i o)] [∀ i o, Fintype (DOut i o)]
    [∀ i o, Fintype (K₀ i o)] (x : In → k) :
    (memberOp f) ((sourceOp f) x) = (targetOp f) ((memberOp f) x) := by
  classical
  exact chain_map_of_sum DIn DOut K₀ (atOrbit f) (atOrbit f) (atRigid f)
    (fun i o ↦ breaking_sum d cl ch wn wp hI hN hP el er ho hi hR f hf i o) x

end JainFirst.Unconditional.CompactChainMaps
