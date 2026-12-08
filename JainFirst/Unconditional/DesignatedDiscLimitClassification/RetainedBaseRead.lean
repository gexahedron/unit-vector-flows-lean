module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BaseFixedEnergy
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.GraphStageRawRead
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightWitness
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core

/-! The actual empty-stage instance keeps the original whole local packet,
the originally selected relative-chain calibration, and the original
physical product chart and centre. The limit datum is not replaced. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBaseRead

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov JainFirst.Pairwise.NativeBaseStageRetained
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {δ rate cap : ℝ}

local notation "s" => (∅ : Finset E)
local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "toV" => toStrip G φ P s
local notation "Chord" => mixedStageChord G (P.data s) s
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

theorem base_original_bubbled_readout
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (Q : ∀ (i o : Chord) (w : Strip (P.data s) i o), Choice i o w)
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hSource : ∀ n, (fderiv ℝ (Q input output (toV input output (u n)).val).chart.sectionMap
      (Q input output (toV input output (u n)).val).center).index = 2) :
    (∀ v, ((B.val.component v).ends D J).length ≠ 1) ∧
    (∀ v, ((B.val.component v).ends D J).length = 2 →
      Nonempty (NativeRawUnaryMain none (some s) (B.val.component v))) ∧
    (∃ C : NativeBubbledMainChain (a := none) (b := some s) B input output,
      (toV input output (u 0)).val.energy = (∑ i,(C.strip i).energy) + nativeBubbleMass B) ∧
    ∀ᶠ n : ℕ in atTop, (D).configurationClass X (unaryInputs D none (some s) input) output (u n) =
      B.class D J := by
  classical
  let src (n : ℕ) : Strip (P.data s) input output := (toV input output (u n)).val
  have hNonstationary : (src 0).Nonstationary := (toV input output (u 0)).property
  obtain ⟨p,c,hc,hH⟩ := base_retained_hamiltonian_nonzero G φ P
    (i := input) (o := output) (src 0) hNonstationary
  have hR n : (src n).energy = (u n).val.2.solution.energy :=
    (readback G φ P s input output (u n)).2.1
  have hFixed (n : ℕ) : (u n).val.2.solution.energy = (u 0).val.2.solution.energy :=
    (hR n).symm.trans ((base_fixed_actual_index_energy_eq G φ P (δ := δ) (rate := rate)
      hPacket hRelative Q (input := input) (output := output)
      (src n) (src 0) ((hSource n).trans (hSource 0).symm)).trans (hR 0))
  exact GraphStageRawRead.graph_stage_original_bubbled_readout G φ P
    («s» := (∅ : Finset E)) (input := input) (output := output) (u := u) (B := B) h p hc hH hFixed

end JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBaseRead

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBaseRead.base_original_bubbled_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBaseRead.base_original_bubbled_readout
