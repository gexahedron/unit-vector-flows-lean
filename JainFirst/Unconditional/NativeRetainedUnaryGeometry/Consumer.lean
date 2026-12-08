module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Strips

/-!
# Independent consumers of the original retained unary-geometry contract

These applications use arbitrary original stage data (the empty stage is
included explicitly) and the original local height datum. No realization,
marked-data equality, class identification, boundary-structure identity or
Maslov compatibility is supplied as a premise. The named producer APIs
must discharge all those obligations on the same datum and physical map.

This is an independent consumer of the unary-geometry contribution. It
does not import the separate base index-two breaking contribution.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer

open Floer _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 Extraction OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- The original stage consumer receives the same pair datum, actual
unary geometry, frozen boundary structures and native Maslov functions,
and simultaneously reads the actual quotient point, physical map, energy
and complete integral class. There is no nonempty-stage restriction. -/
theorem stage_original_contract
    (s : Finset E) (input output : mixedStageChord G (P.data s) s)
    (u : (Stage.geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output) :
    (Stage.geometry G φ P s).pairData none (some s) = P.data s ∧
      UnaryMarkedStripData (Stage.geometry G φ P s) ∧
      UnaryStripRealization (Stage.geometry G φ P s) none (some s) ∧
      (∀ x : Dart E → UnitSphere,
        (P.data s).complexStructure.tangentEndomorphism (0, x) =
          (Stage.boundaryStructure (E := E) none).toEndomorphism x ∧
        (P.data s).complexStructure.tangentEndomorphism (1, x) =
          (Stage.boundaryStructure (some s)).toEndomorphism x) ∧
      (∀ B : DiscClass G.vertexConstraint,
        Stage.boundaryMaslov G φ none B = nativeSelectedStageBoundaryMaslov G φ s false B) ∧
      (∀ B : DiscClass (edgeStage s),
        Stage.boundaryMaslov G φ (some s) B = nativeSelectedStageBoundaryMaslov G φ s true B) ∧
      (let v := Stage.toStrip G φ P s input output u
       Stage.quotientHomeomorph G φ P s input output
         (moduliPoint (Stage.geometry G φ P s) ![none, some s]
           (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u) =
           stripPoint (P.data s) input output v ∧
       v.val.map = u.val.2.map.comp (UnaryStrip.expandedUnaryStripSlice u.val.1) ∧
       v.val.energy = u.val.2.solution.energy ∧
       (Stage.geometry G φ P s).configurationClass ![none, some s]
         (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u =
           mixedStagePairClassMap G s v.val.polygonClass ∧
       EqOn (stripMap v.val.map)
         (u.val.2.solution.toFun ∘ UnaryStrip.unaryFullStripChart u.val.1) Floer.closedStrip) := by
  refine ⟨Stage.pairData G φ P s, Stage.markedStripData G φ P s,
    Stage.realization G φ P s, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Stage.lower_structure G φ P s x, Stage.upper_structure G φ P s x⟩
  · intro B
    exact Stage.lower_maslov G φ s B
  · intro B
    exact Stage.upper_maslov G φ s B
  · exact ⟨Stage.quotientHomeomorph_apply G φ P s input output u,
      Stage.readback G φ P s input output u⟩

/-- The protected empty-stage consumer is an application on precisely
`P.data ∅`, its vertex/torus labels and its complete original class map.
It uses no stage-nonemptiness or replacement-product premise. -/
theorem base_original_readback
    (input output : mixedStageChord G (P.data ∅) ∅)
    (u : (Stage.geometry G φ P ∅).Configurations ![none, some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output) :
    (Stage.geometry G φ P ∅).pairData none (some ∅) = P.data ∅ ∧
      UnaryMarkedStripData (Stage.geometry G φ P ∅) ∧
      UnaryStripRealization (Stage.geometry G φ P ∅) none (some ∅) ∧
      (let v := Stage.toStrip G φ P ∅ input output u
       Stage.quotientHomeomorph G φ P ∅ input output
         (moduliPoint (Stage.geometry G φ P ∅) ![none, some ∅]
           (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output u) =
           stripPoint (P.data ∅) input output v ∧
       v.val.map = u.val.2.map.comp (UnaryStrip.expandedUnaryStripSlice u.val.1) ∧
       v.val.energy = u.val.2.solution.energy ∧
       (Stage.geometry G φ P ∅).configurationClass ![none, some ∅]
         (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output u =
           mixedStagePairClassMap G ∅ v.val.polygonClass ∧
       EqOn (stripMap v.val.map)
         (u.val.2.solution.toFun ∘ UnaryStrip.unaryFullStripChart u.val.1) Floer.closedStrip) := by
  obtain ⟨hPair, hMarked, hRealization, _, _, _, hReadback⟩ :=
    stage_original_contract G φ P ∅ input output u
  exact ⟨hPair, hMarked, hRealization, hReadback⟩

/-- The original local consumer retains exactly F, aL, the complete
ordered Hamiltonian chord paths, both physical boundary labels and the
full integral strip class. Auxiliary geometric data are constructed by
the producer, not assumed by this application. -/
theorem trine_original_contract
    {ε₀ : ℝ} (F₀ : TrineKleinHilbertHeightFamily ε₀)
    (a₀ : JainFirst.Analysis.HilbertParameters)
    (input output : HamiltonianChord (F₀.data a₀) globalTrine globalEquators)
    (u : (Trine.geometry F₀ a₀).Configurations ![false, true]
      (unaryInputs (Trine.geometry F₀ a₀) false true input) output) :
    (Trine.geometry F₀ a₀).pairData false true = F₀.data a₀ ∧
      UnaryMarkedStripData (Trine.geometry F₀ a₀) ∧
      UnaryStripRealization (Trine.geometry F₀ a₀) false true ∧
      (∀ x : TrineProduct,
        (F₀.data a₀).complexStructure.tangentEndomorphism (0, x) =
          (Trine.boundaryStructure false).toEndomorphism x ∧
        (F₀.data a₀).complexStructure.tangentEndomorphism (1, x) =
          (Trine.boundaryStructure true).toEndomorphism x) ∧
      (∀ (side : Bool) (B : DiscClass (stripLabels globalTrine globalEquators side)),
        Trine.boundaryMaslov side B = trineNativeBoundaryMaslov side
          (Eq.mp (congrArg (fun A : Set TrineProduct ↦ DiscClass A)
            (show stripLabels globalTrine globalEquators side =
              (if side then globalEquators else globalTrine) from by
                cases side <;> rfl)) B)) ∧
      (let v := Trine.toStrip F₀ a₀ input output u
       Trine.quotientHomeomorph F₀ a₀ input output
         (moduliPoint (Trine.geometry F₀ a₀) ![false, true]
           (unaryInputs (Trine.geometry F₀ a₀) false true input) output u) =
           stripPoint (F₀.data a₀) input output v ∧
       v.val.map = u.val.2.map.comp (UnaryStrip.expandedUnaryStripSlice u.val.1) ∧
       v.val.energy = u.val.2.solution.energy ∧
       (Trine.geometry F₀ a₀).configurationClass ![false, true]
         (unaryInputs (Trine.geometry F₀ a₀) false true input) output u = v.val.polygonClass ∧
       EqOn (stripMap v.val.map)
         (u.val.2.solution.toFun ∘ UnaryStrip.unaryFullStripChart u.val.1) Floer.closedStrip) := by
  refine ⟨Trine.pairData F₀ a₀, Trine.markedStripData F₀ a₀,
    Trine.realization F₀ a₀, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Trine.lower_structure F₀ a₀ x, Trine.upper_structure F₀ a₀ x⟩
  · intro side B
    exact Trine.boundaryMaslov_actual side B
  · exact ⟨Trine.quotientHomeomorph_apply F₀ a₀ input output u,
      Trine.readback F₀ a₀ input output u⟩

end JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer

/-- info: 'JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer.stage_original_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer.stage_original_contract

/-- info: 'JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer.base_original_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer.base_original_readback

/-- info: 'JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer.trine_original_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeRetainedUnaryGeometry.Consumer.trine_original_contract
