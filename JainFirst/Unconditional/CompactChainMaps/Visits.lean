module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Levels
public import JainFirst.Unconditional.MovingChainMaps.Algebra
public import JainFirst.Unconditional.MovingChainMaps.Read
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! An end records a complete intermediate path, an actual rigid member and a native isolated translation class. -/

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

local instance ccVisitsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open MovingEndInverse MovingChainMaps ContinuationLimitUniqueness

local notation "In" => HamiltonianChord Pp L₀ L₁
local notation "Out" => HamiltonianChord Pm L₀ L₁

abbrev Rigid (low high : BraneData IX X)
    (F : CompactContinuationFamily (E := E) Pm Pp) (p : HilbertParameters) (δ : ℝ)
    (L₀ L₁ : Set X) (i : HamiltonianChord Pp L₀ L₁) (o : HamiltonianChord Pm L₀ L₁) :=
  {u : ContinuationStrip (F.family.data p) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val //
    AtIndex (Z := Z) (family := F.family) (a := p) low high δ u 0}

local notation "K₀" => Rigid (Z := Z) low high F p δ L₀ L₁
local notation "Brk" => Breaks (fun i o : In ↦ SplitProduct.IsolatedStrip i o)
  (fun i o : Out ↦ SplitProduct.IsolatedStrip i o) K₀

def Trace {i : In} {o : Out} (u : ℕ → Sol i o) {x : In} {y : Out} (w : Sol x y)
    (e : Bool) {A : StripData σ} {a b : HamiltonianChord A L₀ L₁} (v : Strip A a b) : Prop :=
  ∃ l : ℕ → ℝ, Tendsto l atTop (if e then atTop else atBot) ∧
    SmoothReading (I := IX) (fun n ↦ (u n).map) (fun _ ↦ 0) w.map ∧
    SmoothReading (I := IX) (fun n ↦ (u n).map) l v.map ∧
    Tendsto (fun n ↦ (u n).energy) atTop (𝓝 (w.energy + v.energy))

local notation "traceOf" iv:max ov:max xv:max yv:max => Trace (F := F) (p := p)
  (i := iv) (o := ov) (x := xv) (y := yv)

def Visits {i : In} {o : Out} (u : ℕ → Sol i o) : Brk i o → Prop
  | .inl j => ∃ a : {v : Strip Pm j.1 o // v.Nonstationary},
      stripPoint Pm j.1 o a = j.2.2.val ∧ (traceOf i o i (j.1)) u j.2.1.val false a.val
  | .inr j => ∃ a : {v : Strip Pp i j.1 // v.Nonstationary},
      stripPoint Pp i j.1 a = j.2.2.val ∧ (traceOf i o (j.1) o) u j.2.1.val true a.val

local notation "seen" iv:max ov:max => Visits (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)

theorem read_split {i : In} {o : Out} (u : ℕ → Sol i o)
    (x : In) (y : Out) (w : Sol x y) (hw : At w 0)
    (e : Bool) {a b : HamiltonianChord (Ends e) L₀ L₁} (v : Strip (Ends e) a b)
    (hv : OpenOrbit v) (hr : (traceOf i o x y) u w e v)
    (hp : if e then y.val = o.val ∧ x.val = b.val ∧ a.val = i.val
      else b.val = o.val ∧ a.val = y.val ∧ x.val = i.val) :
    ∃ j : Brk i o, (seen i o) u j := by
  obtain ⟨hn,hi⟩ := hv
  cases e
  · change b.val = o.val ∧ a.val = y.val ∧ x.val = i.val at hp
    have ex : x = i := Subtype.ext hp.2.2
    have ea : a = y := Subtype.ext hp.2.1
    have eb : b = o := Subtype.ext hp.1
    subst x a b
    exact ⟨.inl ⟨y,⟨w,hw⟩,⟨stripPoint Pm y o ⟨v,hn⟩,hi⟩⟩,⟨⟨v,hn⟩,rfl,hr⟩⟩
  · change y.val = o.val ∧ x.val = b.val ∧ a.val = i.val at hp
    have ey : y = o := Subtype.ext hp.1
    have ea : a = i := Subtype.ext hp.2.2
    have eb : b = x := Subtype.ext hp.2.1.symm
    subst y a b
    exact ⟨.inr ⟨x,⟨w,hw⟩,⟨stripPoint Pp i x ⟨v,hn⟩,hi⟩⟩,⟨⟨v,hn⟩,rfl,hr⟩⟩


end JainFirst.Unconditional.CompactChainMaps
