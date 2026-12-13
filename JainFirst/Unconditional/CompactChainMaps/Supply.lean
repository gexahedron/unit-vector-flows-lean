module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Fibre
public import JainFirst.Unconditional.CompactChainMaps.Cut
public import JainFirst.Unconditional.CompactChainMaps.Recenter
public import JainFirst.Unconditional.CompactChainMaps.Product
public import JainFirst.Unconditional.MovingChainMaps.Coherent
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Identify the two ends of the index-one locus, including their physical weights and the covered sequences. -/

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

local instance ccSupplyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local notation "observes" iv:max ov:max => Sees (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)

local notation "tailFor" iv:max ov:max => TailAt (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)


variable [Nonempty (Dart E)]

def ReadOrbit (low high : BraneData IX X) (L₀ L₁ : Set X) (P : StripData σ)
    (hl : low.support = L₀) (hh : high.support = L₁) : Prop :=
  ∀ {i o : HamiltonianChord P L₀ L₁} (v : Strip P i o),
    OpenOrbit v → OrbitOne low high hl hh v

def Rays (low high : BraneData IX X) (F : CompactContinuationFamily (E := E) Pm Pp)
    (p : HilbertParameters) (δ : ℝ) (L₀ L₁ : Set X) : Prop :=
  (∀ {i : HamiltonianChord Pp L₀ L₁} {z o : HamiltonianChord Pm L₀ L₁} (u : Rigid (Z := Z) low high F p δ L₀ L₁ i z) (v : Strip Pm z o), OpenOrbit v →
    CoveredRay (F.family.data p) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val
      false u.val.map v.map (u.val.energy + v.energy)) ∧
  (∀ {i z : HamiltonianChord Pp L₀ L₁} {o : HamiltonianChord Pm L₀ L₁} (u : Rigid (Z := Z) low high F p δ L₀ L₁ z o) (v : Strip Pp i z), OpenOrbit v →
    CoveredRay (F.family.data p) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val
      true u.val.map v.map (u.val.energy + v.energy))

theorem output_tail (d : FrameData low high Pm Pp L₀ L₁)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    {hl : low.support = L₀} {hh : high.support = L₁}
    (ho : ReadOrbit low high L₀ L₁ Pm hl hh) (hR : Rays (Z := Z) low high F p δ L₀ L₁)
    {i : In} {z o : Out} (u : K₀ i z) (j : SplitProduct.IsolatedStrip z o)
    {k : Type} [Field k] (f : Cl → k) (hf : ∀ a b, f (a + b) = f a * f b)
    {w : carrier i o → k} (hw : ∀ a : Sol i o, w ((cpt i o) a) = f a.polygonClass) :
    (tailFor i o) w (.inl ⟨z,u,j⟩) (f (rep j).val.polygonClass * f u.val.polygonClass) := by
  obtain ⟨g,hc,ht,hg⟩ := hR.1 u (rep j).val (rep_open j)
  have he := output_product d hI hl hh u (rep j).val (ho _ (rep_open j)) g ht
  refine ⟨(cpt i o) ∘ g,good (Z := Z) (low := low) (high := high) (F := F)
    (p := p) (δ := δ) (i := i) (o := o) (g := g) hc ?_,?_,?_⟩
  · filter_upwards [he] with r hr
    exact ⟨⟨g r,hr.1,rfl⟩,by rw [hw,hr.2,hf]⟩
  · exact ⟨one_pos,tendsto_const_nhds,ht,(rep j).property⟩
  intro y hy
  obtain ⟨a,ha,v,hq,hr⟩ := hy
  obtain ⟨l,hl',hr',hs,hE⟩ := trace_rep (F := F) (p := p) j (v := v) hq
    (i := i) (o := o) a (x := i) (y := z) u.val false hr
  exact hits (Z := Z) (low := low) (high := high) (F := F) (p := p) (δ := δ)
    (i := i) (o := o) (g := g) (u := a) (y := y) ha (hg a l hl' hr' hs hE)

theorem input_tail (d : FrameData low high Pm Pp L₀ L₁)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    {hl : low.support = L₀} {hh : high.support = L₁}
    (ho : ReadOrbit low high L₀ L₁ Pp hl hh) (hR : Rays (Z := Z) low high F p δ L₀ L₁)
    {i z : In} {o : Out} (u : K₀ z o) (j : SplitProduct.IsolatedStrip i z)
    {k : Type} [Field k] (f : Cl → k) (hf : ∀ a b, f (a + b) = f a * f b)
    {w : carrier i o → k} (hw : ∀ a : Sol i o, w ((cpt i o) a) = f a.polygonClass) :
    (tailFor i o) w (.inr ⟨z,u,j⟩) (f u.val.polygonClass * f (rep j).val.polygonClass) := by
  obtain ⟨g,hc,ht,hg⟩ := hR.2 u (rep j).val (rep_open j)
  have he := input_product d hI hl hh u (rep j).val (ho _ (rep_open j)) g ht
  refine ⟨(cpt i o) ∘ g,good (Z := Z) (low := low) (high := high) (F := F)
    (p := p) (δ := δ) (i := i) (o := o) (g := g) hc ?_,?_,?_⟩
  · filter_upwards [he] with r hr
    exact ⟨⟨g r,hr.1,rfl⟩,by rw [hw,hr.2,hf]⟩
  · exact ⟨one_pos,tendsto_const_nhds,ht,(rep j).property⟩
  intro y hy
  obtain ⟨a,ha,v,hq,hr⟩ := hy
  obtain ⟨l,hl',hr',hs,hE⟩ := trace_rep (F := F) (p := p) j (v := v) hq
    (i := i) (o := o) a (x := z) (y := o) u.val true hr
  exact hits (Z := Z) (low := low) (high := high) (F := F) (p := p) (δ := δ)
    (i := i) (o := o) (g := g) (u := a) (y := y) ha (hg a l hl' hr' hs hE)


end JainFirst.Unconditional.CompactChainMaps
