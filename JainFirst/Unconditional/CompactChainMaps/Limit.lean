module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Extraction
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! A central level carrying all the energy gives convergence of the entire compactified square. -/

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

local instance ccLimitFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem central_limit
    (d : FrameData low high Pm Pp L₀ L₁)
    {x : HamiltonianChord Pp L₀ L₁} {y : HamiltonianChord Pm L₀ L₁}
    (u : ℕ → Sol x y)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {Fam : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement Fam} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → X}
    (C : MatchedLevelChain Ends (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set X)) u S δc δe B χ Zc vc)
    (hB : ∀ n, (u n).energy ≤ B)
    (hres : ∀ W : Set Point, IsCompact W → W ⊆ Floer.closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (hχ : 0 < χ) (hδ : 0 < δc) (hm : C.Matched)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy)) :
    C.central.inChord.val = x.val ∧ C.central.outChord.val = y.val ∧
    Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 C.central.strip.map) := by
  obtain ⟨hb₀,hb₁,hv,hw,hl,hh,hn,hp,fn,fp⟩ := d
  let _ := hv.1
  let _ := hw.1
  have hf := (hσ).isNondegenerate
  obtain ⟨ho,hi⟩ := unbroken_paths C hf hχ hE hm
  refine ⟨hi,ho,limit_of_mass C hf ?_ (fun _ ↦ isCompact_univ) ?_
    (rN := 0) (rP := 1) (compact_selected_exact_endpoint_ray F p false)
    (compact_selected_exact_endpoint_ray F p true) ?_ ⟨y,rfl⟩ ⟨x,rfl⟩ hB hres hχ hδ hm hE⟩
  · intro b
    cases b
    · exact complete_end hv hw hl hh hn
    · exact complete_end hv hw hl hh hp
  · intro b
    obtain ⟨r,hr,h⟩ := compact_selected_escaping_limits F p hv.2.1 hw.2.1
      (hl ▸ hv.2.2.isClosed : IsClosed L₀) (hh ▸ hw.2.2.isClosed : IsClosed L₁) hl hh b
    refine ⟨r,hr,?_⟩
    intro w t ht A hA
    obtain ⟨τ,Q,a,hτ,_,_,hp',hv'⟩ :=
      h hr le_rfl (input := x) (output := y) w t ht hA
    exact ⟨τ,Q,a,hτ,hp',hv'⟩
  · intro b
    cases b
    · exact fn
    · exact fp


end JainFirst.Unconditional.CompactChainMaps
