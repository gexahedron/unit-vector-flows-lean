module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Fibre
public import JainFirst.Unconditional.CompactChainMaps.Weight
public import JainFirst.Unconditional.CompactChainMaps.Shape
public import JainFirst.Unconditional.CompactChainMaps.Alternatives
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Each compact comparison satisfies a weighted boundary formula once its two actual families of tails have been supplied. -/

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

local instance ccCutFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
local notation "labelOf" iv:max ov:max => shape (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)

def Sees {i : In} {o : Out} (y : ℕ → (ones i o)) (j : Brk i o) : Prop :=
  ∃ u : ℕ → Sol i o, (∀ n, (cpt i o) (u n) = (y n).val) ∧ (seen i o) u j

local notation "observes" iv:max ov:max => Sees (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)

theorem fixed_cases [Nonempty (Dart E)] [SimplyConnectedSpace X]
    (d : FrameData low high Pm Pp L₀ L₁)
    (cl : Calibrated low) (ch : Calibrated high)
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hN : EndReadings low high L₀ L₁ Pm δ)
    (hP : EndReadings low high L₀ L₁ Pp δ)
    (el : EvenWinding low) (er : EvenWinding high)
    (i : In) (o : Out) (y : ℕ → (ones i o)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ((∃ z : (ones i o), Tendsto (y ∘ τ) atTop (𝓝 z)) ∨
      ∃ j : Brk i o, (observes i o) (y ∘ τ) j) := by
  have ht (n : ℕ) : ∃ u : Sol i o, At u 1 ∧ (cpt i o) u = (y n).val := (y n).property
  choose u hu hy using ht
  obtain ⟨τ,hτ,h⟩ := compact_alternatives d cl ch wn wp hI hN hP el er i o u hu
  refine ⟨τ,hτ,?_⟩
  rcases h with ⟨z,hz,hz'⟩|⟨j,hj⟩
  · refine .inl ⟨⟨(cpt i o) z,z,hz,rfl⟩,tendsto_subtype_rng.2 (tendsto_subtype_rng.2 ?_)⟩
    exact hz'.congr (fun n ↦ congrArg Subtype.val (hy (τ n)))
  exact .inr ⟨j,u ∘ τ,fun n ↦ hy (τ n),hj⟩

def TailAt {i : In} {o : Out} {k : Type} (w : carrier i o → k) (j : Brk i o) (x : k) : Prop :=
  Realizes (ones i o) (fun _ ↦ 1) Subtype.val w x ((labelOf i o) j)
    (fun y ↦ (observes i o) y j)

local notation "tailFor" iv:max ov:max => TailAt (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)


theorem fixed_cut [Nonempty (Dart E)] [SimplyConnectedSpace X]
    (d : FrameData low high Pm Pp L₀ L₁)
    (cl : Calibrated low) (ch : Calibrated high)
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hN : EndReadings low high L₀ L₁ Pm δ)
    (hP : EndReadings low high L₀ L₁ Pp δ)
    (el : EvenWinding low) (er : EvenWinding high)
    (i : In) (o : Out) {k : Type} [Field k] [CharP k 2] (f : Cl → k)
    [Fintype (Brk i o)] (x : Brk i o → k)
    (hx : ∀ w : carrier i o → k, (∀ u : Sol i o, w ((cpt i o) u) = f u.polygonClass) →
      ∀ j, (tailFor i o) w j (x j)) :
    ∑ j, x j = 0 := by
  let _ := fixed_countable (F := F) (p := p) i o
  obtain ⟨w,hw,he⟩ := fixed_weight hI i o f
  exact cut_by_shape (fixed_real (Z := Z) (low := low) (high := high) (F := F) (p := p) (δ := δ) i o)
    (τ := fun _ ↦ 1) continuous_const (fun _ _ ↦ one_pos) (p := Subtype.val)
    continuous_subtype_val w hw x (labelOf i o)
    (fun j l h ↦ same_end (Z := Z) (low := low) (high := high) (F := F)
      (p := p) (δ := δ) (i := i) (o := o) (j := j) (k := l) h)
    (observes i o) (fixed_cases d cl ch wn wp hI hN hP el er i o) (hx w he)


end JainFirst.Unconditional.CompactChainMaps
