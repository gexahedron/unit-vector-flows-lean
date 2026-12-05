module

public import JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range

/-!
# Physical energy bounds for the retained proper-stage fixed-index fibres

For one original ordered chord pair, a nonempty fixed-index fibre has the
energy of any one of its actual strips; an empty fibre has bound zero. The
finite complete chord carriers and finite nonempty-stage set give one bound,
at each fixed integer index, for every such fibre of the same member.

All indices are those of the actual derivatives of the retained section
charts. The datum, weight, sections and full chord paths are unchanged. No
strip-finiteness, regularity or initial energy cutoff is assumed.

The statement concerns stages different from the empty stage, where those
retained sections exist. It makes no native base-index assertion. In the
chosen proof the protected base count is supplied separately by the accepted
local packet and its product-count construction; base regularity and its
continuation-end spectral gap are separate obligations.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E

local instance nativeSelectedStageEnergyBoundExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- A fixed actual retained index gives a nonnegative physical energy bound
on the whole original same-ended proper-stage fibre, including an empty one. -/
theorem nativeSelectedStage_fixedIndex_energy_bound
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    (i o : mixedStageChord G (family.data stage) stage) (k : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Strip (family.data stage) i o,
      (fderiv ℝ (selectedSection G φ family hw hs u).chart.sectionMap 0).index = k →
        u.energy ≤ B := by
  classical
  by_cases h : ∃ v : Strip (family.data stage) i o,
      (fderiv ℝ (selectedSection G φ family hw hs v).chart.sectionMap 0).index = k
  · obtain ⟨v, hv⟩ := h
    refine ⟨max 0 v.energy, le_max_left _ _, fun u hu ↦ ?_⟩
    have hEnergy := nativeSelectedStage_chart_fixedIndex_energy_eq G φ family hw hs u v
      (hu.trans hv.symm)
    exact hEnergy.le.trans (le_max_right _ _)
  · exact ⟨0, le_rfl, fun u hu ↦ (h ⟨u, hu⟩).elim⟩

/-- At each fixed integer index, one nonnegative bound is chosen before all
nonempty stages, complete original ordered chord pairs and actual strips of
the same member. The bound uses no finiteness of strip or moduli carriers. -/
theorem nativeSelectedStage_fixedIndex_uniform_energy_bound
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) (k : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (stage : Finset E) (hs : stage ≠ ∅)
      (i o : mixedStageChord G (family.data stage) stage) (u : Strip (family.data stage) i o),
      (fderiv ℝ (selectedSection G φ family hw hs u).chart.sectionMap 0).index = k →
        u.energy ≤ B := by
  classical
  let Stages := {stage : Finset E // stage ≠ ∅}
  let Chords (s : Stages) := mixedStageChord G (family.data s.val) s.val
  let : ∀ s : Stages, Finite (Chords s) := fun s ↦
    chordFiniteness G φ axes F aL family s.val
  let Pairs := Σ s : Stages, (Chords s) × (Chords s)
  let : Finite Pairs := inferInstance
  have hPair (q : Pairs) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : Strip (family.data q.1.val) q.2.1 q.2.2,
        (fderiv ℝ (selectedSection G φ family hw q.1.property u).chart.sectionMap 0).index = k →
          u.energy ≤ B :=
    nativeSelectedStage_fixedIndex_energy_bound G φ family hw q.1.property q.2.1 q.2.2 k
  choose bound _hNonneg hBound using hPair
  obtain ⟨M, hM⟩ := (Set.finite_range bound).bddAbove
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro stage hs i o u hIndex
  let q : Pairs := ⟨⟨stage, hs⟩, i, o⟩
  have hEnergy : u.energy ≤ bound q := hBound q u hIndex
  exact hEnergy.trans ((hM (Set.mem_range_self q)).trans (le_max_right _ _))

end JainFirst.Pairwise
