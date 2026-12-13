module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Pair
public import JainFirst.Unconditional.MovingTotalHomotopy.Follows
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Recover the index and class on each of the two ends of a compact continuation space. -/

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

local instance ccProductFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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


open MovingTotalHomotopy

variable [Nonempty (Dart E)]

theorem output_product (d : FrameData low high Pm Pp L₀ L₁)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hl : low.support = L₀) (hh : high.support = L₁)
    {i : In} {z o : Out} (u : K₀ i z) (v : Strip Pm z o) (ho : OrbitOne low high hl hh v)
    (g : ℝ → Sol i o) (hg : Follows (fun R ↦ (g R).map) false u.val.map v.map) :
    ∀ᶠ R in atTop, At (g R) 1 ∧
      (g R).polygonClass = v.polygonClass + u.val.polygonClass := by
  obtain ⟨_,_,hv,hw,_,_,_,_,_,_⟩ := id d
  subst L₀ L₁
  have hs := sewn_class d v.toContinuation u.val g (l := (fun x ↦ -x)) (r := (fun _ ↦ 0)) hg
    (by simp only [zero_sub,neg_neg]; exact tendsto_id)
  have ha := member_rep (Z := Z) (F := F) (p := p) (low := low) (high := high) (δ := δ)
    (i := i) (o := z) u.val u.property
  have hb := orbit_rep (low := low) (high := high) v ho
  filter_upwards [hs] with r hr
  rw [Strip.toContinuation_polygonClass] at hr
  obtain ⟨k,hk,_⟩ := index_reading hI (i := i) (o := o) (g r)
  have hc := member_rep (Z := Z) (F := F) (p := p) (low := low) (high := high) (δ := δ)
    (i := i) (o := o) (g r) hk
  have he : k = 1 := by simpa using index_sum hv hw hc hb ha hr
  exact ⟨he ▸ hk,hr⟩

theorem input_product (d : FrameData low high Pm Pp L₀ L₁)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hl : low.support = L₀) (hh : high.support = L₁)
    {i z : In} {o : Out} (u : K₀ z o) (v : Strip Pp i z) (ho : OrbitOne low high hl hh v)
    (g : ℝ → Sol i o) (hg : Follows (fun R ↦ (g R).map) true u.val.map v.map) :
    ∀ᶠ R in atTop, At (g R) 1 ∧
      (g R).polygonClass = u.val.polygonClass + v.polygonClass := by
  obtain ⟨_,_,hv,hw,_,_,_,_,_,_⟩ := id d
  subst L₀ L₁
  have hs := sewn_class d u.val v.toContinuation g (l := (fun _ ↦ 0)) (r := id) hg
    (by simp only [id_eq,sub_zero]; exact tendsto_id)
  have ha := member_rep (Z := Z) (F := F) (p := p) (low := low) (high := high) (δ := δ)
    (i := z) (o := o) u.val u.property
  have hb := orbit_rep (low := low) (high := high) v ho
  filter_upwards [hs] with r hr
  rw [Strip.toContinuation_polygonClass] at hr
  obtain ⟨k,hk,_⟩ := index_reading hI (i := i) (o := o) (g r)
  have hc := member_rep (Z := Z) (F := F) (p := p) (low := low) (high := high) (δ := δ)
    (i := i) (o := o) (g r) hk
  have he : k = 1 := by simpa using index_sum hv hw hc ha hb hr
  exact ⟨he ▸ hk,hr⟩


end JainFirst.Unconditional.CompactChainMaps
