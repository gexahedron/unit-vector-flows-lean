module

public import JainFirst.Pairwise.NativeBaseStageLocalRegularity
public import JainFirst.Pairwise.OrdinaryStageBaseStripProductSection
public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Floer.StripCore

/-!
# Actual base strips and their retained product derivatives

Restrict the original full chord pair and the original actual base strip
to its vertex factors. Select each factor's exact-centre realized section
once, including stationary factors, at the same local packet weight. The
actual nonlinear product of those same sections has onto derivative on
the original graph weighted raw-jet source and residual target.

The product tubular realization is a separate remaining geometric proof;
the result below is not asserted to close native base-stage regularity.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 TrineAmbient TrineReindex NativeInterface.V2
open GraphCoefficients JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS
open OrdinaryStageBase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "e" => vertexDartEquiv G φ
local notation "A" => (fun _ : V ↦ piData D)
local notation "H" => baseHamiltonian G φ axes F aL P
local notation "J" => baseComplexStructure G φ axes F aL P
local notation "L" => mem_vertexConstraint_iff G φ
local notation "U" => mem_base_torus G φ
local notation "cr" => chordRestrict e A (P.data ∅) H L U
local notation "Chord" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

/-- Restrict the full original chord path to its original vertex block.
Tuple regrouping and native-label conversion preserve the literal path. -/
def localBaseChord (v : V) (i : Chord) : HamiltonianChord D globalTrine globalEquators :=
  nativeLabelChordEquiv.symm (tupleChord D (cr v i))

/-- Restrict the actual strip, preserving its actual full map, equation,
energy finiteness and the original restricted pair of chord paths. -/
def localBaseStrip (v : V) {i o : Chord} (u : Strip (P.data ∅) i o) :
    Strip D (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o) :=
  (nativeLabelStripHomeomorph
    (x := localBaseChord G φ F aL P v i)
    (y := localBaseChord G φ F aL P v o)).symm
      (tupleStrip D (blockStrip e A (P.data ∅) H J L U v u))

omit [DecidableEq V] in
/-- The local strip is the tuple readout of the original strip, with no
translation, isotopy, replacement strip or reselected ends. -/
theorem localBaseStrip_map (v : V) {i o : Chord} (u : Strip (P.data ∅) i o) :
    (localBaseStrip G φ F aL P v u).map = tupleMap (blockMapC e v u.map) := rfl

/-- One coherent family of literal local sections at the retained weight
has a vanishing completed nonlinear product and an onto actual derivative
on the original graph raw-jet completion. Empty vertex types are allowed. -/
theorem exists_actualBase_productResidual_regular
    {δ : ℝ} {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    (hOff : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output),
      u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    (i o : Chord) (u : Strip (P.data ∅) i o) :
    ∃ c : ∀ v, StripSectionChart D (localBaseChord G φ F aL P v i)
        (localBaseChord G φ F aL P v o) 4 δ,
    ∃ b : ∀ v, StripW1p δ (c v).planes 4,
      (∀ v, (c v).SectionRealized D _ _ (trineArcBrane false) (trineArcBrane true) ∧
        b v ∈ (c v).core ∧
        (c v).map (b v) = tupleMap (blockMapC e v u.map)) ∧
      let planes := fun v ↦ (c v).planes
      let centre := (baseStripSourceEquiv G φ δ planes 4).symm b
      let sectionMap := baseStripProductSection G φ δ planes 4 (fun v ↦ (c v).sectionMap)
      let derivative := baseStripProductDerivative G φ δ planes 4
        (fun v ↦ fderiv ℝ (c v).sectionMap (b v))
      centre ∈ baseStripProductRegion G φ δ planes 4 (fun v ↦ (c v).core) ∧
      sectionMap centre = 0 ∧ HasFDerivAt sectionMap derivative centre ∧ Surjective derivative := by
  classical
  choose c hc b hb hm hz hd hs using fun v ↦
    exists_local_exactCentre_regularSection P.local_pos P.local_lt_pi F aL hAcc hOff
      (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o)
      (localBaseStrip G φ F aL P v u)
  refine ⟨c, b, fun v ↦ ⟨hc v, hb v, (hm v).trans (localBaseStrip_map G φ F aL P v u)⟩,
    ?_, ?_, ?_, ?_⟩
  · intro v hv
    change (baseStripSourceEquiv G φ δ (fun v ↦ (c v).planes) 4
      ((baseStripSourceEquiv G φ δ (fun v ↦ (c v).planes) 4).symm b)) v ∈ (c v).core
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hb v
  · apply baseStripProductSection_zero
    intro v
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hz v
  · apply baseStripProductSection_hasFDerivAt
    intro v
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hd v
  · exact baseStripProductDerivative_surjective G φ δ (fun v ↦ (c v).planes) 4
      (fun v ↦ fderiv ℝ (c v).sectionMap (b v)) hs

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.localBaseChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.localBaseChord

/-- info: 'JainFirst.Pairwise.NativeBaseStage.localBaseStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.localBaseStrip

/-- info: 'JainFirst.Pairwise.NativeBaseStage.localBaseStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.localBaseStrip_map

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_actualBase_productResidual_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_actualBase_productResidual_regular
