module

public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.TrinePrescribedArcs
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.Floer.StripCore

/-! Fixed nonzero values of the actual unchanged autonomous Hamiltonians.
The empty carriers are eliminated separately, not given a fictitious value. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold InnerProductSpace

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
  _root_.JainFirst.Pairwise.TrineReindex
open Unconditional.OrdinaryStage Unconditional.PSS

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private theorem original_trine_height_point_first :
    (((globalArcEndPoint false false).1 : Vec3) 0) = 1 := by
  rw [globalArcEndPoint,circleMap_axisPoint_firstCoordinate]
  simp [endAngle]

/-- The retained local height has a single nonzero value at every time,
at an explicit point of the original target. -/
theorem trine_retained_hamiltonian_nonzero
    {ε : ℝ} (hε : 0 < ε) (F : TrineKleinHilbertHeightFamily ε)
    (aL : Analysis.HilbertParameters) :
    ∃ x : TrineProduct, ∃ c : ℝ, c ≠ 0 ∧ ∀ t,(F.data aL).hamiltonian (t,x) = c := by
  refine ⟨globalArcEndPoint false false,-ε,neg_ne_zero.2 hε.ne',fun t ↦ ?_⟩
  rw [F.height aL,firstSphereHeightHamiltonian]
  change -ε * (((globalArcEndPoint false false).1 : Vec3) 0) = -ε
  rw [original_trine_height_point_first,mul_one]

section Degenerate

variable {V E : Type} [Fintype E]

/-- On an empty graph's target no actual strip is nonstationary. -/
theorem no_nonstationary_strip_of_empty_vertices [IsEmpty V]
    (G : Graph V E) (A : StripData (sphereProductForm (Dart E))) {L₀ L₁ : Set (Dart E → UnitSphere)}
    {i o : HamiltonianChord A L₀ L₁} (u : Strip A i o) : ¬ u.Nonstationary := by
  rintro ⟨s,s',t,hne⟩
  apply hne
  funext d
  exact isEmptyElim (G.tail d.1)

end Degenerate

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

/-- The original protected base Hamiltonian is nonzero without changing
its scalar normalization, whenever a nonstationary source exists. -/
theorem base_retained_hamiltonian_nonzero
    {i o : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) i o) (hu : u.Nonstationary) :
    ∃ x : Dart E → UnitSphere, ∃ c : ℝ, c ≠ 0 ∧ ∀ t,(P.data ∅).hamiltonian (t,x) = c := by
  have hV : Nonempty V := by
    rcases isEmpty_or_nonempty V with h | h
    · let : IsEmpty V := h
      exact ((no_nonstationary_strip_of_empty_vertices G (P.data ∅) u) hu).elim
    · exact h
  let : Nonempty V := hV
  let x : Dart E → UnitSphere := fun _ ↦ (globalArcEndPoint false false).1
  let c : ℝ := (Fintype.card V : ℝ) * (-ε)
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := V)).ne'
  refine ⟨x,c,mul_ne_zero hcard (neg_ne_zero.2 P.local_pos.ne'),fun t ↦ ?_⟩
  rw [P.base,GraphCoefficients.vertexProductStripData_hamiltonian]
  calc
    _ = ∑ _ : V, (-ε) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [piData_hamiltonian,F.height aL,firstSphereHeightHamiltonian]
      change -ε * (((globalArcEndPoint false false).1 : Vec3) 0) = -ε
      rw [original_trine_height_point_first,mul_one]
    _ = c := by simp [c,nsmul_eq_mul]

/-- A height datum has a nonzero value at the configuration of unit
vectors in its own axial directions. This uses the unshifted scalar. -/
theorem ordinary_height_retained_hamiltonian_nonzero
    {s : Finset E} (hs : HeightStage G s) (hAxis : ∃ d,axes d ≠ 0) :
    ∃ x : Dart E → UnitSphere, ∃ c : ℝ, c ≠ 0 ∧ ∀ t,(P.data s).hamiltonian (t,x) = c := by
  classical
  let x (d : Dart E) : UnitSphere :=
    if h : axes d = 0 then (globalArcEndPoint false false).1
    else ⟨‖axes d‖⁻¹ • axes d, by
      have hpos := norm_pos_iff.mpr h
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']⟩
  let c : ℝ := ∑ d, ‖axes d‖
  have hc : 0 < c := by
    obtain ⟨d,hd⟩ := hAxis
    exact Finset.sum_pos' (fun j _ ↦ norm_nonneg (axes j)) ⟨d,Finset.mem_univ _,norm_pos_iff.mpr hd⟩
  refine ⟨x,c,hc.ne',fun t ↦ ?_⟩
  rw [P.height s hs]
  unfold mixedStageRoundData sphereHeightStripData
  change sphereProductHeight axes x = c
  unfold sphereProductHeight
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : axes d = 0
  · simp [x,hd,sphereHeightComponent]
  · simp only [x,dite_eq_right hd,sphereHeightComponent,Subtype.coe_mk,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [(norm_pos_iff.mpr hd).ne']

/-- The genuinely zero-H branch of the ordinary family with disjoint
final supports has no original input chord. -/
theorem no_input_of_disjoint_zero_height_final (h : FinalDisjoint G)
    (i : mixedStageChord G (P.data Finset.univ) Finset.univ) : False :=
  (isEmpty_chords_final P h).false i

end Ordinary

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_retained_hamiltonian_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_retained_hamiltonian_nonzero

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.base_retained_hamiltonian_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.base_retained_hamiltonian_nonzero

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.ordinary_height_retained_hamiltonian_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.ordinary_height_retained_hamiltonian_nonzero
