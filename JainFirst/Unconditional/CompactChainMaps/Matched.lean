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

/-! A matched extraction at fixed compact data, including the transported outgoing middle Hamiltonian. -/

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

local instance ccMatchedFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem matched (F : CompactContinuationFamily (E := E) Pm Pp)
    (p : HilbertParameters) (d : FrameData low high Pm Pp L₀ L₁) :
    CompactMatchedOrderedLevelsFor F p L₀ L₁ := by
  have ha := complete_member F p d
  obtain ⟨hb₀,hb₁,hv,hw,hl,hh,hm,hp,fm,fp⟩ := d
  let _ := hv.1
  let _ := hw.1
  let _ := compact_carrier hv
  let _ := compact_carrier hw
  refine compactMatchedOrderedLevelsFor_of_ordered F p
    ⟨low,hv.1,hb₀,compact_carrier hv,hv.2.1,hl⟩
    ⟨high,hw.1,hb₁,compact_carrier hw,hw.2.1,hh⟩ ha
    (complete_end hv hw hl hh hm) (complete_end hv hw hl hh hp) fm fp ?_
  subst L₀ L₁
  refine compact_selected_ordered_of_fixed_labels F p low high hv.2.1 hw.2.1 rfl rfl ?_ ?_
  · intro b
    cases b
    · exact fm
    · exact fp
  · obtain ⟨m,hm₀,hm₁⟩ := compact_native_tail_energy_gap Pm low high hm fm
    obtain ⟨n,hn₀,hn₁⟩ := compact_native_tail_energy_gap Pp low high hp fp
    refine ⟨min m n,lt_min hm₀ hn₀,?_⟩
    intro b
    cases b
    · exact fun i o u h ↦ (min_le_left _ _).trans (hm₁ i o u h)
    · exact fun i o u h ↦ (min_le_right _ _).trans (hn₁ i o u h)


end JainFirst.Unconditional.CompactChainMaps
