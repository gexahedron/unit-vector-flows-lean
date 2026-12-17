module

public import JainFirst.Unconditional.StageGluing.Frames.Interfaces
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-!
# The base-stage literal preglue in the vertex charts

At the protected base stage the literal preglue is the original-dart assembly of the local
chart preglues of the vertex packet (`BasePregluePacket.map_formula`). On the buffer
`|s| ≤ 2` of the neck, where both translated local strips are read in the vertex chart
`ψ_j = (baseChart middle j).chart`, the local preglue is the forward chord flow of `ψ_j.symm` of
the interpolated coordinate `ξ_j R` (`chordFlowPreglue_eq_tube_of_buffer`). The base Hamiltonian
flow restricts to the local flow blockwise (`base_chordFlow_local`). Hence, for every axes `a` with
the base Hamiltonian, the straightened literal preglue at the dart `e⟨j, k⟩` is exactly
`toPi (ψ_j.symm (ξ_j R z)) k` there (`straightened_eq_chart`); and `ψ_j.symm 0` reads the middle
chord (`toPi_baseChart_symm_zero`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StageGluing.Frames.BaseNeck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue JainFirst.Pairwise.TrineReindex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- Reading one factor of a triple does not increase distance. -/
theorem dist_toPi_le (p q : TrineProduct) (k : Fin 3) :
    dist (toPi p k) (toPi q k) ≤ dist p q := by
  have h1 : dist p.1 q.1 ≤ dist p q := by
    simp only [Prod.dist_eq]
    exact le_max_left _ _
  have h2 : dist p.2.1 q.2.1 ≤ dist p q := by
    simp only [Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h3 : dist p.2.2 q.2.2 ≤ dist p q := by
    simp only [Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  fin_cases k
  · exact h1
  · exact h2
  · exact h3

/-- A certificate of the original construction at the base stage is a vertex packet. -/
theorem exists_basePacket_of_construction {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (h : OriginalConstruction G φ P ∅ input middle output u v R m) :
    ∃ B : BasePregluePacket G φ P u v R, B.map = m := by
  cases h with
  | base B => exact ⟨B, rfl⟩
  | height hs _ => exact absurd rfl hs

/-- The inverse vertex chart at the centre reads the middle chord, dart by dart. -/
theorem toPi_baseChart_symm_zero {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (middle : mixedStageChord G (P.data ∅) ∅) (j : V) (k : Fin 3) :
    toPi ((baseChart G φ P middle j).chart.symm 0) k =
      middle.val chordStart (Unconditional.PSS.vertexDartEquiv G φ ⟨j, k⟩) := by
  have h0 : (baseChart G φ P middle j).chart.symm 0 =
      (baseChord G φ P j middle).val chordStart := by
    rw [← (baseChart G φ P middle j).center_zero]
    exact (baseChart G φ P middle j).chart.toPartialEquiv.left_inv
      (baseChart G φ P middle j).center_mem
  rw [h0]
  change toPi (toTuple (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j
    (middle.val chordStart))) k = _
  rw [toPi_toTuple]
  rfl

/-- **Chart form of the straightened literal base preglue.** On the buffer (both translated local
strips in the vertex chart), the straightened literal preglue at the dart `e⟨j, k⟩` is the `k`-th
factor of the inverse vertex chart at the interpolated coordinate. Any axes with the base
Hamiltonian. -/
theorem straightened_eq_chart {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (hm : FullPhysicalPreglue G u v R m) (B : BasePregluePacket G φ P u v R) (hB : B.map = m)
    (a : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian)
    (j : V) (k : Fin 3) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip)
    (hu : stripMap (chordFlowStraightenedMap isSymplectic_trineProductForm.isNondegenerate
        (baseStrip G φ P j u)) (z + (R, 0)) ∈ (baseChart G φ P middle j).chart.source)
    (hv : stripMap (chordFlowStraightenedMap isSymplectic_trineProductForm.isNondegenerate
        (baseStrip G φ P j v)) (z - (R, 0)) ∈ (baseChart G φ P middle j).chart.source) :
    stripMap ((FullPhysicalPreglue.core G hm).straightened a) z
        (Unconditional.PSS.vertexDartEquiv G φ ⟨j, k⟩) =
      toPi ((baseChart G φ P middle j).chart.symm
        (chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
          (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R z)) k := by
  subst hB
  have hz2 : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hx : stripMap B.map z = basePreglueFormula G φ P u v R z := B.map_formula G φ P hz
  change chordFlow (mixedStageRoundData a) ((chordParameter z.2 : ChordInterval) : ℝ) 0
      (stripMap B.map z) (Unconditional.PSS.vertexDartEquiv G φ ⟨j, k⟩) = _
  rw [← mixedStageCompatibleCore_chordFlow_eq a hH, hz2, hx]
  have hblock : chordFlow (P.data ∅) z.2 0 (basePreglueFormula G φ P u v R z)
      (Unconditional.PSS.vertexDartEquiv G φ ⟨j, k⟩) =
      toPi (toTuple (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j
        (chordFlow (P.data ∅) z.2 0 (basePreglueFormula G φ P u v R z)))) k := by
    rw [toPi_toTuple]
    rfl
  rw [hblock, base_chordFlow_local G φ P z.2 0 _ j]
  have hloc : toTuple (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j
      (basePreglueFormula G φ P u v R z)) =
      chordFlowChartPreglue (F.data aL) isSymplectic_trineProductForm (baseStrip G φ P j u)
        (baseStrip G φ P j v) (baseChart G φ P middle j).chart R z := by
    unfold basePreglueFormula
    rw [blockRestrict_assemble, toTuple_toPi]
  rw [hloc, chordFlowPreglue_eq_tube_of_buffer (F.data aL) isSymplectic_trineProductForm _ _ _ R
    hu hv]
  congr 1
  change chordFlow (F.data aL) z.2 0 (chordFlow (F.data aL) 0 z.2
    ((baseChart G φ P middle j).chart.symm _)) = _
  rw [chordFlow_trans (F.data aL) isSymplectic_trineProductForm.isNondegenerate, chordFlow_self]

end JainFirst.Unconditional.StageGluing.Frames.BaseNeck
