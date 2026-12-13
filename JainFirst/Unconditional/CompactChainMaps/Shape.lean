module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.MovingTotalHomotopy.Evaluate
public import JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Central
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Distinguish both kinds of breaking by the actual central map and the autonomous translation class. -/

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

local instance ccShapeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

theorem has_rep {A : StripData σ} {i o : HamiltonianChord A L₀ L₁}
    (j : SplitProduct.IsolatedStrip i o) :
    ∃ a : {v : Strip A i o // v.Nonstationary}, stripPoint A i o a = j.val :=
  Quotient.exists_rep j.val

def rep {A : StripData σ} {i o : HamiltonianChord A L₀ L₁}
    (j : SplitProduct.IsolatedStrip i o) := Classical.choose (has_rep j)

theorem rep_eq {A : StripData σ} {i o : HamiltonianChord A L₀ L₁}
    (j : SplitProduct.IsolatedStrip i o) :
    stripPoint A i o (rep j) = j.val := Classical.choose_spec (has_rep j)

theorem rep_open {A : StripData σ} {i o : HamiltonianChord A L₀ L₁}
    (j : SplitProduct.IsolatedStrip i o) : OpenOrbit (rep j).val :=
  ⟨(rep j).property,by
    change IsOpen ({stripPoint A i o (rep j)} : Set (StripModuli i o))
    rw [rep_eq]
    exact j.property⟩

theorem rep_related {A : StripData σ} {i o : HamiltonianChord A L₀ L₁}
    {j k : SplitProduct.IsolatedStrip i o}
    (h : Related (rep j).val.map (rep k).val.map) : j = k := by
  obtain ⟨w,a,b,B,hB,hA,hC⟩ := h
  apply Subtype.ext
  rw [← rep_eq j,← rep_eq k]
  exact (stripPoint_eq_of_frequently_bounded_centres w (rep j) (rep k) a b B hB hA hC).symm

def shape {i : In} {o : Out} : Brk i o → Shape X
  | .inl ⟨_,u,j⟩ => .broken false 1 u.val.map (rep j).val.map
  | .inr ⟨_,u,j⟩ => .broken true 1 u.val.map (rep j).val.map

local notation "labelOf" iv:max ov:max => shape (Z := Z) (low := low) (high := high)
  (F := F) (p := p) (δ := δ) (i := iv) (o := ov)

theorem same_end {i : In} {o : Out} {j k : Brk i o}
    (h : SameEnd ((labelOf i o) j) ((labelOf i o) k)) : j = k := by
  rcases j with ⟨x,u,t⟩|⟨x,u,t⟩ <;> rcases k with ⟨y,w,l⟩|⟨y,w,l⟩ <;>
    simp only [shape,SameEnd,Bool.false_eq_true,Bool.true_eq_false,false_and] at h
  · have he : x = y := Subtype.ext (central_full_ends_eq u.val w.val h.2.2.1).2
    subst y
    have hu : u = w := Subtype.ext (continuation_eq_of_map_eq u.val w.val h.2.2.1)
    have ht : t = l := rep_related h.2.2.2
    subst w l
    rfl
  · have he : x = y := Subtype.ext (central_full_ends_eq u.val w.val h.2.2.1).1
    subst y
    have hu : u = w := Subtype.ext (continuation_eq_of_map_eq u.val w.val h.2.2.1)
    have ht : t = l := rep_related h.2.2.2
    subst w l
    rfl


end JainFirst.Unconditional.CompactChainMaps
