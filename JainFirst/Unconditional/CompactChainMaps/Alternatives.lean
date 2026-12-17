module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Finite
public import JainFirst.Unconditional.MovingChainMaps.Two
public import JainFirst.Unconditional.MovingChainMaps.Charge
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Compactness at index one, on full paths and with translation classes only at the two ends. -/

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

local instance ccAlternativesFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

theorem intact (i : In) (o : Out) (x : In) (y : Out)
    (w : Sol x y) (hw : At w 1) (hx : x.val = i.val) (hy : y.val = o.val) :
    ∃ z : Sol i o, At z 1 ∧ w.map = z.map := by
  obtain rfl : x = i := Subtype.ext hx
  obtain rfl : y = o := Subtype.ext hy
  exact ⟨w,hw,rfl⟩

theorem compact_alternatives [Nonempty (Dart E)] [SimplyConnectedSpace X]
    (d : FrameData low high Pm Pp L₀ L₁)
    (cl : Calibrated low) (ch : Calibrated high)
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hN : EndReadings low high L₀ L₁ Pm δ)
    (hP : EndReadings low high L₀ L₁ Pp δ)
    (el : EvenWinding low) (er : EvenWinding high)
    (i : In) (o : Out) (u : ℕ → Sol i o) (hu : ∀ n, At (u n) 1) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ((∃ z : Sol i o, At z 1 ∧
        Tendsto (fun n ↦ (u (τ n)).map) atTop (𝓝 z.map)) ∨
      ∃ j : Brk i o, (seen i o) (u ∘ τ) j) := by
  obtain ⟨δc,hδc,δe,hδe,χ,hχ,h⟩ := matched F p d
  obtain ⟨_,_,hv,hw,hl,hh,_,_,_,_⟩ := id d
  obtain ⟨B,hB⟩ := (member_bound hl hh cl ch hv hw wn wp hI i o).2 1
  have hb (n) := hB (u n) (hu n)
  obtain ⟨N,Fam,S,Zc,vc,_,_,_,hres,_,C,hm⟩ := h (input := i) (output := o) u hb
  obtain ⟨k,hn,hc,_,ha,hs,ho⟩ := read_levels hI hN hP (x := i) (y := o) u C
  obtain ⟨hk,hE⟩ := compact_one_energy (Z := Z) low high F p δ hv hw cl ch el er hl hh
    (end_jets wn) (end_jets wp) (input := i) (output := o) u C hm hu k hn hc ha
  obtain ⟨j,hj,hz⟩ := single_level k hn hk
  refine ⟨S.subsequence,S.strict_subsequence,?_⟩
  by_cases h0 : j = S.zeroIndex
  · subst j
    have hm₀ := single_mass C (fun t ↦ hs t.val t.property (hz t.val t.property)) hE
    obtain ⟨hx,hy,ht⟩ := central_limit (F := F) (p := p) d (x := i) (y := o) u C
      hb hres hχ hδc hm hm₀
    rw [hj] at hc
    obtain ⟨z,hz',heq⟩ := intact (Z := Z) (low := low) (high := high) (δ := δ) (F := F)
      (p := p) i o C.central.inChord C.central.outChord C.central.strip hc hx hy
    exact .inl ⟨z,hz',heq ▸ ht⟩
  · let t : {x // x ≠ S.zeroIndex} := ⟨j,h0⟩
    obtain ⟨hcen,ht⟩ := no_level_punctures C (hσ).isNondegenerate hδc hδe hE
    obtain ⟨hmass,hpaths⟩ := two_levels C hm t (fun x hx hne ↦ hs x hx (hz x hne)) hE
    rw [hz S.zeroIndex (Ne.symm h0)] at hc
    refine .inr (read_split (Z := Z) (low := low) (high := high) (δ := δ) (F := F)
      (p := p) (i := i) (o := o) (u ∘ S.subsequence)
      C.central.inChord C.central.outChord C.central.strip hc (C.level t).sign
      (C.level t).strip (ho j h0 hj) ?_ hpaths)
    exact ⟨S.centre j,(C.level t).profile.escape,smooth_central C hcen,
      smooth_escaping C t (ht t),hmass⟩


end JainFirst.Unconditional.CompactChainMaps
