module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Fibre
public import JainFirst.Unconditional.CompactChainMaps.Cut
public import JainFirst.Unconditional.MovingChainMaps.Shift
public import JainFirst.Unconditional.MovingChainMaps.Coherent
public import JainFirst.Floer.StripOrbitEnergy
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Realize the weighted tails using the retained representatives of the two native orbit classes. -/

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

local instance ccRecenterFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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


theorem trace_rep {A : StripData σ} {a b : HamiltonianChord A L₀ L₁}
    (j : SplitProduct.IsolatedStrip a b)
    {v : {q : Strip A a b // q.Nonstationary}} (hv : stripPoint A a b v = j.val)
    {i : In} {o : Out} (u : ℕ → Sol i o) {x : In} {y : Out} (w : Sol x y) (e : Bool)
    (ht : (traceOf i o x y) u w e v.val) :
    (traceOf i o x y) u w e (rep j).val := by
  obtain ⟨l,hl,hr,hs,hE⟩ := ht
  have hh : Quotient.mk (stripTranslation a b) (rep j) =
      Quotient.mk (stripTranslation a b) v := (rep_eq j).trans hv.symm
  obtain ⟨c,hc⟩ := Quotient.exact hh
  rw [← (rep j).val.energy_eq_of_translation v.val c hc] at hE
  refine ⟨fun n ↦ l n+c,?_,hr,recenter_smooth hs hc,hE⟩
  cases e
  · exact tendsto_atBot_add_const_right _ c hl
  exact tendsto_atTop_add_const_right _ c hl

theorem hits {i : In} {o : Out} {g : ℝ → Sol i o}
    {u : ℕ → Sol i o} {y : ℕ → (ones i o)}
    (he : ∀ n, (cpt i o) (u n) = (y n).val)
    (hh : Hit (fun R ↦ (g R).map) (fun n ↦ (u n).map)) :
    Hit ((cpt i o) ∘ g) (fun n ↦ (y n).val) := by
  intro B
  filter_upwards [hh B] with n hn
  obtain ⟨r,hr,h⟩ := hn
  refine ⟨r,hr,?_⟩
  rw [← he]
  exact Subtype.ext h

theorem good {i : In} {o : Out} {g : ℝ → Sol i o}
    {k : Type} {w : carrier i o → k} {x : k}
    (hc : ∀ᶠ r in atTop, ContinuousAt (fun t ↦ (g t).map) r)
    (hw : ∀ᶠ r in atTop, (cpt i o) (g r) ∈ (ones i o) ∧ w ((cpt i o) (g r)) = x) :
    GoodTail (ones i o) w x ((cpt i o) ∘ g) := by
  filter_upwards [hc,hw] with r h h'
  exact ⟨h'.1,tendsto_subtype_rng.2 h,h'.2⟩


end JainFirst.Unconditional.CompactChainMaps
