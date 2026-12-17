module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Fibre
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! The chosen compact polygon character is locally constant on the entire fixed native fibre. -/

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

local instance ccWeightFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

theorem fixed_weight (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (i : In) (o : Out) {k : Type} (f : Cl → k) :
    ∃ w : carrier i o → k, IsLocallyConstant w ∧
      ∀ u : Sol i o, w ((cpt i o) u) = f u.polygonClass := by
  choose v hv using fun z : carrier i o ↦ z.property
  let w := fun z : carrier i o ↦ f (v z).polygonClass
  have hc (z : carrier i o) :
      ∃ U : Set C(Sq,X), IsOpen U ∧ z.val ∈ U ∧
        ∀ u : Sol i o, u.map ∈ U → w z = f u.polygonClass := by
    obtain ⟨U,hU,hu,h⟩ :=
      exists_native_polygonClass_neighborhood_of_regularAt
        (family := F.family) (a := p) (δ := δ) (Z := Z)
        (lowerBrane := fun _ ↦ low) (upperBrane := fun _ ↦ high)
        (v z) ((hI i o (v z)).regular)
    refine ⟨U,hU,(hv z) ▸ hu,fun u h' ↦ ?_⟩
    exact congrArg f (h u h')
  refine ⟨w,(IsLocallyConstant.iff_eventually_eq w).2 ?_,?_⟩
  · intro z
    obtain ⟨U,hU,hz,h⟩ := hc z
    filter_upwards [((hU.preimage continuous_subtype_val).mem_nhds hz :
      {y : carrier i o | y.val ∈ U} ∈ 𝓝 z)] with y hy
    exact (h (v y) (by rw [hv]; exact hy)).symm
  · intro u
    obtain ⟨_,_,hu,h⟩ := hc ((cpt i o) u)
    exact h u hu


end JainFirst.Unconditional.CompactChainMaps
