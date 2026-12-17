module

public import JainFirst.Pairwise.NativeSelectedStageChainClass
public import JainFirst.Pairwise.NativeSelectedStageEnergyDegree
import all JainFirst.Pairwise.NativeGraphCoefficientTopology
import all JainFirst.StripCompactnessStripClassesCore

/-!
# The genuine Maslov integer of every closed stage class

The original two-label class is arbitrary and closed, rather than the
difference of two same-ended strips.  Vanishing ambient first homology
decomposes it into an actual lower-vertex and upper-stage relative class.
Their geometric determinant sections give the native closed Maslov
integer, which is twice the original integral graph-degree sum.

This applies in particular to a source minus a matched chain.  It does
not assert an equality with the sum of Fredholm indices: that analytic
endpoint-normalization attachment is separate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeSelectedStageChain

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => Dart E → UnitSphere
local notation "Xₛ" => TopCat.of Pt
local notation "K" stage:max => stripLabels G.vertexConstraint (edgeStage stage)
local notation "L" => mixedStageLabels G
local notation "Zₘ" => ModuleCat.of ℤ ℤ

omit [Fintype V] [DecidableEq E] in
/-- An arbitrary closed original two-label class decomposes into actual
relative classes on precisely its lower and upper physical supports. -/
theorem exists_discClasses_of_closed (stage : Finset E)
    (a : PolygonClass Xₛ (K stage))
    (ha : PolygonClass.boundary (X := Xₛ) (K stage) a = 0) :
    ∃ (lower : DiscClass (M := Pt) G.vertexConstraint)
      (upper : DiscClass (M := Pt) (edgeStage stage)),
      a = PolygonClass.disc (X := Xₛ) (K stage) false lower +
        PolygonClass.disc (X := Xₛ) (K stage) true upper := by
  have hX : (SSet.chainComplex (TopCat.toSSet.obj Xₛ) Zₘ).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact GraphCoefficients.ambient_homologyOne_zero (E := E)
  obtain ⟨q, hq⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero
    (X := Xₛ) (K stage) false hX a ha
  exact ⟨q false, q true, hq.trans ((Fintype.sum_bool _).trans (add_comm _ _))⟩

/-- The actual closed determinant integer of the same original class. -/
def stageClosedClass (stage : Finset E) (a : PolygonClass Xₛ (K stage))
    (ha : PolygonClass.boundary (X := Xₛ) (K stage) a = 0) :
    (PolygonClass.boundary (X := Xₛ) L).ker :=
  ⟨mixedStagePairClassMap G stage a, stagePairClass_boundary_zero G stage a ha⟩

/-- One pair of ordinary classes supplies both the original class identity
and its genuine determinant-Maslov evaluation with the original signs. -/
theorem exists_discClasses_and_maslov_of_closed (stage : Finset E)
    (a : PolygonClass Xₛ (K stage))
    (ha : PolygonClass.boundary (X := Xₛ) (K stage) a = 0) :
    ∃ (lower : DiscClass (M := Pt) G.vertexConstraint)
      (upper : DiscClass (M := Pt) (edgeStage stage)),
      a = PolygonClass.disc (X := Xₛ) (K stage) false lower +
        PolygonClass.disc (X := Xₛ) (K stage) true upper ∧
      mixedStageClosedDeterminantMaslov G φ (stageClosedClass G stage a ha) =
        mixedStageDiscMaslov G φ none lower + mixedStageDiscMaslov G φ (some stage) upper := by
  obtain ⟨lower, upper, hpair⟩ := exists_discClasses_of_closed G stage a ha
  let l : (PolygonClass.boundary (X := Xₛ) L).ker :=
    ⟨PolygonClass.disc (X := Xₛ) L none lower, PolygonClass.boundary_disc (X := Xₛ) L none lower⟩
  let r : (PolygonClass.boundary (X := Xₛ) L).ker :=
    ⟨PolygonClass.disc (X := Xₛ) L (some stage) upper,
      PolygonClass.boundary_disc (X := Xₛ) L (some stage) upper⟩
  have he : stageClosedClass G stage a ha = l + r := by
    apply Subtype.ext
    change mixedStagePairClassMap G stage a =
      PolygonClass.disc (X := Xₛ) L none lower +
        PolygonClass.disc (X := Xₛ) L (some stage) upper
    rw [hpair, map_add, mixedStagePairClassMap_disc_lower, mixedStagePairClassMap_disc_upper]
  refine ⟨lower, upper, hpair, ?_⟩
  rw [he, map_add]
  exact congrArg₂ (· + ·) (mixedStageClosedDeterminantMaslov_disc G φ none lower)
    (mixedStageClosedDeterminantMaslov_disc G φ (some stage) upper)

/-- For every actual closed stage class, the geometric Maslov integer is
twice its original graph degree.  No representation by one strip is used. -/
theorem closedClass_maslov_eq_two_sum_graphDegree (stage : Finset E)
    (a : PolygonClass Xₛ (K stage))
    (ha : PolygonClass.boundary (X := Xₛ) (K stage) a = 0) :
    mixedStageClosedDeterminantMaslov G φ (stageClosedClass G stage a ha) =
      2 * ∑ e : E, polygonDegrees G φ (mixedStagePairClassMap G stage a) e := by
  obtain ⟨lower, upper, hClass, hMaslov⟩ :=
    exists_discClasses_and_maslov_of_closed G φ stage a ha
  have hvec : polygonDegrees G φ (mixedStagePairClassMap G stage a) =
      vertexDegrees G φ lower + stageDegrees stage upper := by
    rw [hClass, map_add, mixedStagePairClassMap_disc_lower, mixedStagePairClassMap_disc_upper,
      map_add]
    change polygonDegrees G φ (PolygonClass.disc (X := Xₛ) (labels G) none lower) +
      polygonDegrees G φ (PolygonClass.disc (X := Xₛ) (labels G) (some stage) upper) = _
    rw [polygonDegrees_disc G φ none lower, polygonDegrees_disc G φ (some stage) upper]
    rfl
  have hsum : (∑ e : E, polygonDegrees G φ (mixedStagePairClassMap G stage a) e) =
      (∑ e : E, vertexDegrees G φ lower e) + ∑ e : E, stageDegrees stage upper e := by
    simp only [hvec, Pi.add_apply, Finset.sum_add_distrib]
  rw [hMaslov, mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees,
    mixedStageDiscMaslov_some_eq_two_sum_stageDegrees, hsum]
  ring

/-- Apply the exact geometric calibration to the original source minus
any matched nonempty chain, retaining both exterior chords and every
stationary component. -/
theorem difference_maslov_eq_two_sum_graphDegree
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G A stage} (source : Strip A input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → mixedStageChord G A stage)
    (u : ∀ i, Strip A (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn) =
      2 * ∑ e : E, polygonDegrees G φ
        (mixedStagePairClassMap G stage (source.polygonClass - ∑ i, (u i).polygonClass)) e :=
  closedClass_maslov_eq_two_sum_graphDegree G φ stage _
    (difference_boundary_zero source inputs outputs u hOut hMatch hIn)

end JainFirst.Pairwise.NativeSelectedStageChain
