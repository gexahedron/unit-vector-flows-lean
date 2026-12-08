module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.NativeUnaryPresentations
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightAxes
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightWitness
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

/-! Actual fixed retained families: the unary presentations follow without
reselecting the Hamiltonian, the strip datum, or its limiting components. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 240000

section Stage

open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {s : Finset E}

local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)

/-- Every literal bubble-free full stage limit is an ordered chain of
actual positive unary configurations on the original labels. -/
theorem stage_native_unary_presentations
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (geometry G φ P s).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hMain : ∀ i, match B.val.component i with | .main .. => True | _ => False) :
    Nonempty (∀ i,UnaryComponentPresentation none (some s) (B.val.component i)) := by
  have hValue : ∃ x : Dart E → UnitSphere,∃ c : ℝ,c ≠ 0 ∧
      ∀ t,(P.data s).hamiltonian (t,x) = c := by
    by_cases hs : s = ∅
    · subst s
      exact base_retained_hamiltonian_nonzero G φ P
        (toStrip G φ P ∅ input output (u 0)).val (toStrip G φ P ∅ input output (u 0)).property
    · by_cases hFinal : s = Finset.univ ∧ FinalDisjoint G
      · obtain ⟨rfl,hDis⟩ := hFinal
        exact (no_input_of_disjoint_zero_height_final G φ P hDis input).elim
      · have hV : Nonempty V := by
          obtain ⟨e,_⟩ := Finset.nonempty_iff_ne_empty.2 hs
          exact ⟨G.tail e⟩
        let : Nonempty V := hV
        exact ordinary_height_retained_hamiltonian_nonzero G φ P ⟨hs,hFinal⟩
          (nonzero_original_height_axes G φ P)
  obtain ⟨x,c,hc,hH⟩ := hValue
  refine native_retained_unary_presentations (mixedStageLabels G) (P.data s)
    (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E))
    J (B := B) h ?_ x hc hH
  intro i
  have hi := hMain i
  cases he : B.val.component i with
  | main n Y y z d f => exact True.intro
  | disc _ _ => simp [he] at hi
  | sphere _ _ _ => simp [he] at hi

end Stage

section Trine

open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

local notation "D" => geometry F aL
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "J" => boundaryStructure

/-- The same actual presentation for the unchanged selected local height datum. -/
theorem trine_native_unary_presentations
    (hε : 0 < ε) {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (geometry F aL).Configurations X (unaryInputs D false true input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D false true input) output u B)
    (hMain : ∀ i, match B.val.component i with | .main .. => True | _ => False) :
    Nonempty (∀ i,UnaryComponentPresentation false true (B.val.component i)) := by
  obtain ⟨x,c,hc,hH⟩ := trine_retained_hamiltonian_nonzero hε F aL
  refine native_retained_unary_presentations (stripLabels globalTrine globalEquators) (F.data aL)
    triangleProductStructure triangleProductStructure_compatible J (B := B) h ?_ x hc hH
  intro i
  have hi := hMain i
  cases he : B.val.component i with
  | main n Y y z d f => exact True.intro
  | disc _ _ => simp [he] at hi
  | sphere _ _ _ => simp [he] at hi

end Trine

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.stage_native_unary_presentations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.stage_native_unary_presentations

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_native_unary_presentations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_native_unary_presentations
