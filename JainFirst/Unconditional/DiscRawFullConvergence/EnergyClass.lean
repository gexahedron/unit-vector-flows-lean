module

public import JainFirst.Unconditional.DiscFaceIndex.ClassIndexTwo
public import JainFirst.Unconditional.DiscFaceIndex.SmoothingTrineIndex
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
public import JainFirst.Pairwise.MixedStageSelectedEnergyDegree
public import JainFirst.Pairwise.NativeSelectedStageEnergyDegree
public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Floer.HamiltonianStationaryStripCore

/-! Exact energy of the original minimal-disc class, without a Fredholm
index, a new class, a new datum, or a convergence hypothesis. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.DiscRawFullConvergence

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open OrdinaryStage NativeDiscFacePreglue DiscFaceIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- The original full class, transported to the strip label at its original side. -/
def ordinaryFaceDiscClass {s : Finset E}
    {x : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s x side) :
    DiscClass (stripLabels G.vertexConstraint (edgeStage s) side) := by
  cases side <;> exact a.1.val

/-- Both original boundary labels and every stage, including the empty stage. -/
theorem ordinaryFace_energy_of_class {s : Finset E}
    {x : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s x side) (g : Strip (P.data s) x x)
    (hg : g.polygonClass = (chordStationaryStrip (P.data s) x).polygonClass +
      PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (stripLabels G.vertexConstraint (edgeStage s)) side (ordinaryFaceDiscClass G φ P a)) :
    g.energy = 2 * Real.pi := by
  have he := GraphCoefficients.SelectedEnergyDegree.mixedStage_energy_sub_eq_two_pi_mul_graphDegree
    G φ (OrderedLevels.stageNondegenerate G φ axes F aL P s)
    g (chordStationaryStrip (P.data s) x)
  have hm := nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree
    G φ g (chordStationaryStrip (P.data s) x)
  have ht : mixedStageClosedDeterminantMaslov G φ
      (mixedStageClosedStripDifference G g (chordStationaryStrip (P.data s) x)) = 2 := by
    cases side
    · exact mixedStageClosedDeterminantMaslov_lowerFace G φ a g hg
    · exact mixedStageClosedDeterminantMaslov_upperFace G φ a g hg
  rw [ht] at hm
  have hd : (∑ e : E, GraphCoefficients.polygonDegrees G φ
      (mixedStagePairClassMap G s
        (g.polygonClass - (chordStationaryStrip (P.data s) x).polygonClass)) e) = 1 := by
    omega
  rw [chordStationaryStrip_energy, sub_zero, hd] at he
  simpa only [Int.cast_one, mul_one] using he

/-- Native energy positivity is a consequence of the original disc class. -/
theorem ordinaryFace_energy_pos_of_class {s : Finset E}
    {x : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s x side) (g : Strip (P.data s) x x)
    (hg : g.polygonClass = (chordStationaryStrip (P.data s) x).polygonClass +
      PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (stripLabels G.vertexConstraint (edgeStage s)) side (ordinaryFaceDiscClass G φ P a)) :
    0 < g.energy := by
  rw [ordinaryFace_energy_of_class G φ P a g hg]
  positivity

/-- The same retained local trine datum has class-area equal to physical energy. -/
theorem trineFace_energy_of_class {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (a : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side a.1.val).val) :
    g.energy = 2 * Real.pi := by
  have h := trineSameEnd_classArea_eq_energy hεL hπ F aL g
  rw [hg, trineFace_classArea a] at h
  exact h.symm

/-- The original local class supplies positivity before collars are constructed. -/
theorem trineFace_energy_pos_of_class {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (a : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side a.1.val).val) :
    0 < g.energy := by
  rw [trineFace_energy_of_class hεL hπ a g hg]
  positivity

end JainFirst.Unconditional.DiscRawFullConvergence
