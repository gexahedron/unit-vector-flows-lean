module

public import JainFirst.Pairwise.NativeSelectedStageChainEnergy
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.TrineNativeDeterminantMaslov
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
public import JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.NativeSelectedStageChainClass

/-! The existing selected nondegenerate and trine height energy laws
make the same full relative class on the same full ends determine the
original energy, also at the protected base stage. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.V4 NativeInterface.V2 Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeSelectedStageChain JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}

/-- Use precisely the original stage area law with a single level of
the same outer chords. Equality of the actual two-label integral class
forces the original energy equality. -/
theorem retained_stage_energy_eq_of_class_eq
    (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    {input output : mixedStageChord G (P.data s) s}
    (u v : Strip (P.data s) input output) (h : u.polygonClass = v.polygonClass) :
    u.energy = v.energy := by
  let i : Fin 1 → mixedStageChord G (P.data s) s := fun _ ↦ input
  let o : Fin 1 → mixedStageChord G (P.data s) s := fun _ ↦ output
  let w : ∀ j : Fin 1, Strip (P.data s) (i j) (o j) := fun _ ↦ v
  let hMatch : ∀ j : Fin 0, i j.castSucc = o j.succ := fun j ↦ j.elim0
  have hArea := energy_sub_eq_pi_mul_closedMaslov G φ u (N := 0) i o w rfl hMatch rfl
    (JainFirst.Unconditional.OrderedLevels.stageNondegenerate G φ axes F aL P s)
  have hz : stageClosedDifference G u (N := 0) i o w rfl hMatch rfl = 0 := by
    apply Subtype.ext
    change mixedStagePairClassMap G s (u.polygonClass - ∑ j, (w j).polygonClass) = 0
    simp only [Fin.sum_univ_one,w,h,sub_self,map_zero]
  rw [hz, map_zero, Int.cast_zero, mul_zero, Fin.sum_univ_one] at hArea
  exact sub_eq_zero.mp hArea

/-- For the original local-S member both selected height chords are
literally constant paths, so their equal Hamiltonian endpoint terms
cancel in the actual relative-area identity. -/
theorem retained_trine_energy_eq_of_class_eq
    (hε : 0 < ε) (hπ : ε < Real.pi) (F₀ : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters)
    {input output : HamiltonianChord (F₀.data a) globalTrine globalEquators}
    (u v : Strip (F₀.data a) input output) (h : u.polygonClass = v.polygonClass) :
    u.energy = v.energy := by
  obtain ⟨o,b,ho⟩ := firstSphereHeight_fourChord_classification
    (F₀.data a) ε (F₀.height a) hε hπ output
  obtain ⟨i,c,hi⟩ := firstSphereHeight_fourChord_classification
    (F₀.data a) ε (F₀.height a) hε hπ input
  have hU := trineNativeClassArea_eq_energy_sub_hamiltonian u ho hi
  have hV := trineNativeClassArea_eq_energy_sub_hamiltonian v ho hi
  rw [h,hV] at hU
  linarith only [hU]

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.retained_stage_energy_eq_of_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.retained_stage_energy_eq_of_class_eq

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.retained_trine_energy_eq_of_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.retained_trine_energy_eq_of_class_eq
