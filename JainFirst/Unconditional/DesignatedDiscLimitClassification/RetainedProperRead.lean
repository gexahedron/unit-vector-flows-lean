module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.ChainEnergySplit
public import JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightAxes
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightWitness
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core

/-! Split exact original selected stage bubble-limit inputs from the final pruning. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProperRead

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {s : Finset E}

local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "toV" => toStrip G φ P s

theorem proper_original_bubbled_readout
    {δ : ℝ} (hw : StageWeight G φ P δ) (hs : s ≠ ∅)
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hSource : ∀ n,(selectedSection G φ P hw hs (toV input output (u n)).val).linearization.index = 2) :
    (∀ v, ((B.val.component v).ends D J).length ≠ 1) ∧
    (∀ v, ((B.val.component v).ends D J).length = 2 →
      Nonempty (NativeRawUnaryMain none (some s) (B.val.component v))) ∧
    (∃ C : NativeBubbledMainChain (a := none) (b := some s) B input output,
      (toV input output (u 0)).val.energy = (∑ i,(C.strip i).energy) + nativeBubbleMass B) ∧
    ∀ᶠ n : ℕ in atTop, (D).configurationClass X (unaryInputs D none (some s) input) output (u n) =
      B.class D J := by
  classical
  let src n := (toV input output (u n)).val
  have hHeight : HeightStage G s := by
    refine ⟨hs,?_⟩
    rintro ⟨rfl,hd⟩
    exact (@IsEmpty.false _ (hw.2.2 hd) input).elim
  obtain ⟨e,_⟩ := Finset.nonempty_iff_ne_empty.2 hs
  let : Nonempty V := ⟨G.tail e⟩
  obtain ⟨p,c,hc,hH⟩ := ordinary_height_retained_hamiltonian_nonzero G φ P hHeight
    (nonzero_original_height_axes G φ P)
  let hU := markedStripData G φ P s
  have hNoOne := native_bubbled_limit_no_one_end (mixedStageLabels G) (P.data s)
    (V4.potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) J h p hc hH
  obtain ⟨C⟩ := native_bubbled_limit_ordered_main_chain (P.data s) hU
    (fun _ _ ↦ rfl) p hc hH (by simp) h hNoOne
  have hR n : (src n).energy = (u n).val.2.solution.energy :=
    (readback G φ P s input output (u n)).2.1
  have hFixed n : (u n).val.2.solution.energy = (u 0).val.2.solution.energy :=
    (hR n).symm.trans ((nativeSelectedStage_fixedIndex_energy_eq G φ P hw hs (src n) (src 0)
      ((hSource n).trans (hSource 0).symm)).trans (hR 0))
  obtain ⟨hConserve,hClass⟩ := native_limit_energy_and_eventual_integral_class h hFixed
  obtain ⟨hEnds,_,_,_⟩ := unary_bubbled_main_spine h hNoOne
  refine ⟨hNoOne,?_,⟨C,(hR 0).trans (hConserve.symm.trans (C.original_energy_split hEnds))⟩,hClass⟩
  exact fun v hv ↦ native_bubbled_unary_raw_main (P.data s) hU (fun _ _ ↦ rfl) p hc hH h v hv

end JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProperRead

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProperRead.proper_original_bubbled_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProperRead.proper_original_bubbled_readout
