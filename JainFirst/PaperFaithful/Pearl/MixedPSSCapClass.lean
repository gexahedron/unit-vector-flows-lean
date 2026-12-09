module

public import JainFirst.PaperFaithful.Pearl.MixedPSSChordFilling
public import JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass
public import JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
public import JainFirst.Floer.NormalizedPolygonEndCharges
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass
import all JainFirst.Floer.NormalizedPolygonEndCharges
import all JainFirst.Floer.NormalizedPolygonClass
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.StripClass
import all JainFirst.Floer.ChordReversalChains
import all JainFirst.RelativeEvaluation
import all JainFirst.StripRelativeClassSquare

/-! The one-ended mixed solution closes with the selected chord's actual
reference cap. The orientation of the physical end determines both its
integral end charge and the coefficient of the reference cap. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl.MixedPSS

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (d : PolygonDomain 0) (out : Bool) (P : StripData form) (hJ : form.Compatible J)
  (L : O → Set M) (a : O) (g : HamiltonianChord P (L a) (L a))

local notation "Ambient" => TopCat.of M
local notation "Pair" => TopPair.ofSubset (X := Ambient) (L a)
local notation "labels" => (fun _ : Fin 1 ↦ a)

variable (u : FilledSolution d out P hJ (L a) g)

/-- The counterclockwise expanded interval reads a negative end backward
and a positive end forward in the original physical time. -/
theorem oriented_end_path :
    u.orientedEndPath 0 = if out then reverseChord g.val else g.val := by
  rw [u.orientedEndPath_output]
  cases out
  · ext t
    simp [storedChordPaths, reverseChord_apply, unitInterval.symm_symm]
  · rfl

/-- The two corners of the original labelled side on the expanded disc. -/
theorem side_corners :
    (u.sideMap 0 0 : M) = g.val (if out then 0 else 1) ∧
      (u.sideMap 0 1 : M) = g.val (if out then 1 else 0) := by
  have hpath := oriented_end_path d out P hJ L a g u
  have h₀ := u.sideMap_start_eq_orientedEndPath_end (L := L) (label := labels) 0
  have h₁ := u.sideMap_end_eq_orientedEndPath_start (L := L) (label := labels) 0
  have hn : finRotate 1 (0 : Fin 1) = 0 := Subsingleton.elim _ _
  rw [hn, hpath] at h₀
  rw [hpath] at h₁
  cases out
  · exact ⟨h₀, h₁⟩
  · exact ⟨h₀.trans (reverseChord_finish g.val), h₁.trans (reverseChord_start g.val)⟩

/-- The physically signed open class on the same filled map. For a positive
physical end its actual end interval already points forward. -/
def pieceClass : PolygonClass Ambient L :=
  if out then u.normalizedPolygonClassWithLabels L labels else u.polygonClassWithLabels L labels

private theorem labelledCharge_self {γ : C(ChordInterval, M)}
    (h₀ : γ 0 ∈ L a) (h₁ : γ 1 ∈ L a) :
    labelledChordEndChain L a a γ h₀ h₁ = selfChordEndChain L a γ h₀ h₁ := by
  simp only [labelledChordEndChain, selfChordEndChain, selfPathChain, selfPointChain, map_sub]
  rfl

/-- The full integral end charge, including both corner terms in the original
label, is negative at the physical output and positive at the physical input. -/
theorem pieceClass_boundary :
    PolygonClass.boundary (X := Ambient) L (pieceClass d out P hJ L a g u) =
      if out then -selfChordEndChain L a g.val g.property.1 g.property.2.1
      else selfChordEndChain L a g.val g.property.1 g.property.2.1 := by
  cases out
  · change PolygonClass.boundary (X := Ambient) L (u.polygonClassWithLabels L labels) =
      selfChordEndChain L a g.val g.property.1 g.property.2.1
    have h := u.polygonClassWithLabels_boundary_orientedEnds (L := L) (label := labels)
    rw [Fin.sum_univ_one] at h
    refine h.trans ((labelledChordEndChain_congr_path (L := L) a a
      (oriented_end_path d false P hJ L a g u)
      (u.orientedEndPath_start_mem (L := L) (label := labels) 0)
      (u.orientedEndPath_finish_mem (L := L) (label := labels) 0)
      g.property.1 g.property.2.1).trans (labelledCharge_self L a _ _))
  · change PolygonClass.boundary (X := Ambient) L (u.normalizedPolygonClassWithLabels L labels) =
      -selfChordEndChain L a g.val g.property.1 g.property.2.1
    rw [u.normalizedPolygonClassWithLabels_boundary_endCharges (L := L) (label := labels),
      Fin.sum_univ_zero, zero_sub]
    exact congrArg Neg.neg (labelledCharge_self L a g.property.1 g.property.2.1)

/-- If the positive physical end is expressed in the stored negative
normalization, the reversal of its stored path contributes its full class. -/
theorem input_piece_eq_normalized_add (v : FilledSolution d false P hJ (L a) g) :
    pieceClass d false P hJ L a g v =
      v.normalizedPolygonClassWithLabels L labels + outputReversalClass L (reverseChord g.val) :=
  v.polygonClassWithLabels_eq_normalized_add L labels

private def filledAmbientChain : (Cₛ M).X 2 :=
  let A := explicitPolygonExpansion (mixedPSSPolygonData d out P hJ)
  simplexChain (u.map.comp (boundarySector (A.sideArc 0))) +
    simplexChain (u.map.comp (boundarySector (boundaryArc (A.beginAngle 0) (A.endAngle 0))))

private def filledSideChain : (Cₛ (L a)).X 1 := simplexChain ((u.sideMap 0).comp orientedEdge)

private theorem rawClass_ofChains :
    u.polygonClassWithLabels L labels = PolygonClass.ofChains (X := Ambient) L
      (filledAmbientChain d out P hJ L a g u)
      (PolygonClass.side (X := Ambient) L a 1 (filledSideChain d out P hJ L a g u)) := by
  unfold FilledPolygon.polygonClassWithLabels
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rfl

private def pieceAmbientChain : (Cₛ M).X 2 :=
  if out then filledAmbientChain d out P hJ L a g u - outputReversalChain g.val
  else filledAmbientChain d out P hJ L a g u

private theorem pieceClass_ofChains :
    pieceClass d out P hJ L a g u = PolygonClass.ofChains (X := Ambient) L
      (pieceAmbientChain d out P hJ L a g u)
      (PolygonClass.side (X := Ambient) L a 1 (filledSideChain d out P hJ L a g u)) := by
  cases out
  · exact rawClass_ofChains d false P hJ L a g u
  · change u.normalizedPolygonClassWithLabels L labels = _
    rw [FilledPolygon.normalizedPolygonClassWithLabels, rawClass_ofChains, outputReversalClass]
    simp only [storedChordPaths, ↓reduceIte, pieceAmbientChain, PolygonClass.ofChains, map_sub, map_zero]
    abel

variable (r : SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1)

/-- The signed class after closing the actual physical chord. -/
def cappedConeClass : PolygonClass Ambient L :=
  if out then r.polygonClass L a + pieceClass d out P hJ L a g u
  else pieceClass d out P hJ L a g u - r.polygonClass L a

/-- The ambient representative uses the actual mixed disc's coned sectors,
its signed end correction, and the original cap's two triangles. -/
def cappedAmbientChain : (Cₛ M).X 2 :=
  if out then selfSquareChain r.map + pieceAmbientChain d out P hJ L a g u
  else pieceAmbientChain d out P hJ L a g u - selfSquareChain r.map

private def cappedSideChain : (Cₛ (L a)).X 1 :=
  if out then capSides L a r + filledSideChain d out P hJ L a g u
  else filledSideChain d out P hJ L a g u - capSides L a r

private theorem cappedConeClass_ofChains :
    cappedConeClass d out P hJ L a g u r = PolygonClass.ofChains (X := Ambient) L
      (cappedAmbientChain d out P hJ L a g u r)
      (PolygonClass.side (X := Ambient) L a 1 (cappedSideChain d out P hJ L a g u r)) := by
  cases out <;>
    simp only [cappedConeClass, cappedAmbientChain, cappedSideChain, Bool.false_eq_true, ↓reduceIte,
      pieceClass_ofChains, SelfChordReferenceCap.polygonClass, PolygonClass.ofChains, map_add, map_sub] <;> abel

/-- Capping cancels both the entire chord chain and its two labelled corners. -/
theorem cappedConeClass_boundary :
    PolygonClass.boundary (X := Ambient) L (cappedConeClass d out P hJ L a g u r) = 0 := by
  cases out
  · change PolygonClass.boundary (X := Ambient) L
      (pieceClass d false P hJ L a g u - r.polygonClass L a) = 0
    rw [map_sub, pieceClass_boundary d false P hJ L a g u, r.boundary_polygonClass]
    exact sub_self _
  · change PolygonClass.boundary (X := Ambient) L
      (r.polygonClass L a + pieceClass d true P hJ L a g u) = 0
    rw [map_add, pieceClass_boundary d true P hJ L a g u, r.boundary_polygonClass]
    exact add_neg_cancel _

private theorem cappedChains_boundary :
    PolygonClass.boundary (X := Ambient) L (PolygonClass.ofChains (X := Ambient) L
      (cappedAmbientChain d out P hJ L a g u r)
      (PolygonClass.side (X := Ambient) L a 1 (cappedSideChain d out P hJ L a g u r))) = 0 := by
  rw [← cappedConeClass_ofChains]
  exact cappedConeClass_boundary d out P hJ L a g u r

/-- The canonical actual ordinary relative class is the projection of the
specified capped ambient chain. -/
def cappedRelativeClass : Floer.DiscClass (L a) :=
  projectedCappedRelativeClass L a (cappedAmbientChain d out P hJ L a g u r)
    (cappedSideChain d out P hJ L a g u r) (cappedChains_boundary d out P hJ L a g u r)

/-- The actual capped ambient chain represents that ordinary class. -/
theorem cappedRelativeClass_rep :
    ∃ z : ((Pair).singularChainComplex Zₘ).cycles 2,
      ((Pair).singularChainComplex Zₘ).iCycles 2 z = ((Pair).singularChainComplexπ Zₘ).f 2
        (cappedAmbientChain d out P hJ L a g u r) ∧
      ((Pair).singularChainComplex Zₘ).homologyπ 2 z = cappedRelativeClass d out P hJ L a g u r := by
  let c := cappedAmbientChain d out P hJ L a g u r
  let l := cappedSideChain d out P hJ L a g u r
  let h := cappedChains_boundary d out P hJ L a g u r
  exact ⟨projectedCappedCycle L a c l h, projectedCappedCycle_iCycles L a c l h, rfl⟩

/-- The ordinary capped class gives the same literal class in the common
labelled cone used by the fixed source character. -/
theorem disc_cappedRelativeClass :
    PolygonClass.disc (X := Ambient) L a (cappedRelativeClass d out P hJ L a g u r) =
      cappedConeClass d out P hJ L a g u r := by
  unfold cappedRelativeClass
  rw [disc_projectedCappedRelativeClass]
  exact (cappedConeClass_ofChains d out P hJ L a g u r).symm

variable {k : Type} [Field k] (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)

/-- The input orientation change keeps the explicit reversal weight. -/
theorem input_piece_weight_eq_normalized_times_reversal (v : FilledSolution d false P hJ (L a) g) :
    (w (pieceClass d false P hJ L a g v)).toMul =
      (w (v.normalizedPolygonClassWithLabels L labels)).toMul *
        (w (outputReversalClass L (reverseChord g.val))).toMul := by
  rw [input_piece_eq_normalized_add, map_add, toMul_add]

/-- Specialization uses the original character, with the physical output cap
unit multiplied and the physical input cap unit inverted. -/
theorem capped_character :
    (w (PolygonClass.disc (X := Ambient) L a (cappedRelativeClass d out P hJ L a g u r))).toMul =
      (w (pieceClass d out P hJ L a g u)).toMul *
        (if out then (w (r.polygonClass L a)).toMul else ((w (r.polygonClass L a)).toMul)⁻¹) := by
  rw [disc_cappedRelativeClass d out P hJ L a g u r]
  cases out
  · change (w (pieceClass d false P hJ L a g u - r.polygonClass L a)).toMul = _
    rw [map_sub, toMul_sub, div_eq_mul_inv]
    rfl
  · change (w (r.polygonClass L a + pieceClass d true P hJ L a g u)).toMul = _
    rw [map_add, toMul_add]
    exact mul_comm _ _

end JainFirst.PaperFaithful.Pearl.MixedPSS
