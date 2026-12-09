module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedDecayStrip
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonCoordinates
public import JainFirst.Unconditional.Polygon.Recover.PolygonEndRate
public import JainFirst.Floer.PolygonNativeFilling
public import JainFirst.Floer.UnaryStripOfFilledPolygon
import all JainFirst.Floer.UnaryStripOfFilledPolygon
import all JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.Floer.UnaryStripFullChart
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-! Closed-side C¹ decay for the actual selected polygon ends at every positive arity. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option Floer.V2.Label
local notation "Point" => (ℝ × ℝ)
local notation "T" => Icc (0 : ℝ) 1

private theorem exists_polygon_sameMap_of_data_eq {n : ℕ} {d : PolygonDomain n}
    {A A' : PolygonData d (sphereProductForm (Dart E))}
    {labels labels' : Fin (n + 1) → Set Mₛ} {paths paths' : Fin (n + 1) → C(ChordInterval, Mₛ)}
    (u : Polygon A labels paths) (hA : A = A') (hL : labels = labels') (hP : paths = paths') :
    ∃ (v : Polygon A' labels' paths'), v.toFun = u.toFun := by
  subst A'
  subst labels'
  subst paths'
  exact ⟨u, rfl⟩

section Unary

variable (a : Λ) (X : Fin 2 → Label) (d : PolygonDomain 1)
  (x : ∀ j : Fin 1, (Polygon.selectedGeometry G φ a).Generators (X j.castSucc) (X j.succ))
  (z : (Polygon.selectedGeometry G φ a).Generators (X 0) (X 1))

private theorem exists_cappedUnaryStrip_readback
    (hData : (Polygon.selectedGeometry G φ a).polygonData 1 X d =
      UnaryStrip.polygonData ((Polygon.selectedGeometry G φ a).pairData (X 0) (X 1)) d)
    (u : Polygon ((Polygon.selectedGeometry G φ a).polygonData 1 X d)
      (V2.decoratedLabels G ∘ FloerGeometry.sideLabels X)
      ((Polygon.selectedGeometry G φ a).endPaths X x z)) :
    ∃ v : Strip ((Polygon.selectedGeometry G φ a).pairData (X 0) (X 1)) (x 0) z,
      EqOn (stripMap v.map) (u.toFun ∘ UnaryStrip.unaryFullStripChart d) closedStrip := by
  let lower := V2.decoratedLabels G (X 0)
  let upper := V2.decoratedLabels G (X 1)
  have hL : V2.decoratedLabels G ∘ FloerGeometry.sideLabels X =
      UnaryStrip.unarySideSets lower upper := by
    funext j
    fin_cases j <;> rfl
  have hPaths : (Polygon.selectedGeometry G φ a).endPaths X x z =
      UnaryStrip.unaryEndPaths (x 0) z := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨v, hMap⟩ := exists_polygon_sameMap_of_data_eq u hData hL hPaths
  have hClosed : ∀ j, IsClosed (UnaryStrip.unarySideSets lower upper j) := by
    intro j
    fin_cases j
    · exact isClosed_decoratedLabels G (X 1)
    · exact isClosed_decoratedLabels G (X 0)
  obtain ⟨U, hU⟩ := Polygon.exists_filled (explicitPolygonExpansion _) v hClosed
  refine ⟨UnaryStrip.stripOfFilledPolygon U, ?_⟩
  have hEval := UnaryStrip.stripOfFilledPolygonMap_finite U
  rw [hU, hMap] at hEval
  exact hEval

private theorem exists_cappedSelectedUnaryEnd_decay
    (hData : (Polygon.selectedGeometry G φ a).polygonData 1 X d =
      UnaryStrip.polygonData ((Polygon.selectedGeometry G φ a).pairData (X 0) (X 1)) d)
    (u : Polygon ((Polygon.selectedGeometry G φ a).polygonData 1 X d)
      (V2.decoratedLabels G ∘ FloerGeometry.sideLabels X)
      ((Polygon.selectedGeometry G φ a).endPaths X x z)) (i : Fin 2)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Mₛ W ∞)
    (hψ : (Polygon.selectedGeometry G φ a).endPaths X x z i chordStart ∈ ψ.source)
    (hzero : ψ ((Polygon.selectedGeometry G φ a).endPaths X x z i chordStart) = 0) :
    let w := chordFlowRawEnd ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i)
      (u.toFun ∘ (((Polygon.selectedGeometry G φ a).polygonData 1 X d).endChart i).toFun)
    ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ T,
      w (s, t) ∈ ψ.source ∧ ‖ψ (w (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ w) closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  let out := decide (i = 0)
  let c := UnaryStrip.endOffset i
  let A := Polygon.selectedGeometry G φ a
  let w := chordFlowRawEnd (A.stripDataAtEnd X i) (u.toFun ∘ ((A.polygonData 1 X d).endChart i).toFun)
  obtain ⟨v, hMap⟩ := exists_cappedUnaryStrip_readback G φ a X d x z hData u
  let v' := stripMap (chordFlowStraightenedMap (hσ).isNondegenerate v)
  have hc : (if out then z else x 0).val chordStart = A.endPaths X x z i chordStart := by
    fin_cases i <;> rfl
  obtain ⟨κ, hκ, C, hC, hdec⟩ :=
    exists_cappedSelectedStripEnd_decay G φ a (X 0) (X 1) v out ψ
      (by rw [hc]; exact hψ) (by rw [hc]; exact hzero)
  have hPair : A.stripDataAtEnd X i = A.pairData (X 0) (X 1) := by
    fin_cases i <;> rfl
  have hChart (q : Point) :
      ((A.polygonData 1 X d).endChart i).toFun q =
        UnaryStrip.unaryFullStripChart d (q.1 + c, q.2) := by
    dsimp only [A]
    rw [hData, UnaryStrip.polygonData_endChart, UnaryStrip.unaryEndChart_apply,
      UnaryStrip.canonicalEndChart_apply]
    rfl
  have hEq : EqOn w (fun q ↦ v' (q.1 + c, q.2)) closedStrip := by
    intro q hq
    have hq' : (q.1 + c, q.2) ∈ closedStrip := hq
    have he := stripMap_chordFlowStraightenedMap (hσ).isNondegenerate v hq'
    change chordFlow (A.stripDataAtEnd X i) q.2 0 (u.toFun (((A.polygonData 1 X d).endChart i).toFun q)) =
      stripMap (chordFlowStraightenedMap (hσ).isNondegenerate v) (q.1 + c, q.2)
    rw [hPair, hChart q, he, hMap hq']
    rfl
  exact ⟨κ, hκ, exists_cappedEndDecay_translate w v' ψ ψ.source out c hEq hκ hC hdec⟩

end Unary

section Stable

variable (a : Λ) {n : ℕ} (X : Fin (n + 1) → Label) (d : PolygonDomain n)
  (x : ∀ j : Fin n, (Polygon.selectedGeometry G φ a).Generators (X j.castSucc) (X j.succ))
  (z : (Polygon.selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))

private theorem exists_cappedSelectedStableEnd_decay (hn : 2 ≤ n)
    (u : Polygon ((Polygon.selectedGeometry G φ a).polygonData n X d)
      (V2.decoratedLabels G ∘ FloerGeometry.sideLabels X)
      ((Polygon.selectedGeometry G φ a).endPaths X x z)) (i : Fin (n + 1))
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Mₛ W ∞)
    (hψ : (Polygon.selectedGeometry G φ a).endPaths X x z i chordStart ∈ ψ.source)
    (hzero : ψ ((Polygon.selectedGeometry G φ a).endPaths X x z i chordStart) = 0) :
    let w := chordFlowRawEnd ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i)
      (u.toFun ∘ (((Polygon.selectedGeometry G φ a).polygonData n X d).endChart i).toFun)
    ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ T,
      w (s, t) ∈ ψ.source ∧ ‖ψ (w (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ w) closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  let A := Polygon.selectedGeometry G φ a
  let w := chordFlowRawEnd (A.stripDataAtEnd X i) (u.toFun ∘ ((A.polygonData n X d).endChart i).toFun)
  let lower (j : Fin (n + 1)) : Label := Fin.cases (X 0) (fun k : Fin n ↦ X k.castSucc) j
  let upper (j : Fin (n + 1)) : Label := Fin.cases (X (Fin.last n)) (fun k : Fin n ↦ X k.succ) j
  let g : HamiltonianChord (A.stripDataAtEnd X i)
      (V2.decoratedLabels G (lower i)) (V2.decoratedLabels G (upper i)) :=
    Fin.cases (motive := fun j : Fin (n + 1) ↦ HamiltonianChord (A.stripDataAtEnd X j)
      (V2.decoratedLabels G (lower j)) (V2.decoratedLabels G (upper j))) z x i
  have hg : A.endPaths X x z i = g.val := by cases i using Fin.cases <;> rfl
  let p := A.endPaths X x z i chordStart
  have hp : g.val chordStart = p := congrArg (fun c : C(ChordInterval, Mₛ) ↦ c chordStart) hg.symm
  let e : Fibre ≃L[ℝ] W :=
    (ψ.isLocalDiffeomorphAt Iₛ 𝓘(ℝ, W) (n := ∞) hψ).mfderivToContinuousLinearEquiv (by simp)
  let χ := ψ.trans (e.symm.toPartialDiffeomorph (n := ∞))
  have hs : χ.source = ψ.source := by
    change (ψ.trans (e.symm.toPartialDiffeomorph (n := ∞))).source = ψ.source
    rw [PartialDiffeomorph.trans_source]
    change ψ.source ∩ ψ ⁻¹' (univ : Set W) = ψ.source
    simp
  have hχ : g.val chordStart ∈ χ.source := by
    rw [hp, hs]
    exact hψ
  have hχzero : χ (g.val chordStart) = 0 := by
    rw [hp]
    change e.symm (ψ p) = 0
    rw [hzero, map_zero]
  obtain ⟨γ, hγ, hdec⟩ := Polygon.Recover.exists_selectedPolygonEnd_rate G φ
  have hγpos := (Polygon.selectedWeight_pos G φ).trans hγ
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγpos
  obtain ⟨C, hC, hbound⟩ := hdec a hn X d u i g hg χ hχ hχzero κ hκ (half_lt_self hγpos)
  let B := (‖e.toContinuousLinearMap‖ + 1) * C
  have hB : 0 < B := mul_pos (by positivity) hC
  refine ⟨κ, hκ, B, hB, ?_⟩
  have he : ψ ∘ w = e ∘ (χ ∘ w) := by
    funext q
    change ψ (w q) = e (e.symm (ψ (w q)))
    exact (e.apply_symm_apply _).symm
  filter_upwards [hbound] with s hst t ht
  have hq : (s, t) ∈ closedStrip := ht
  have hst' : w (s, t) ∈ χ.source ∧ ‖χ (w (s, t))‖ +
      ‖fderivWithin ℝ (χ ∘ w) closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|) := hst t ht
  refine ⟨hs ▸ hst'.1, ?_⟩
  have hv : ψ (w (s, t)) = e (χ (w (s, t))) := congrFun he (s, t)
  rw [hv, he, e.comp_fderivWithin (cappedEnd_uniqueDiffOn_closedStrip _ hq)]
  calc
    _ ≤ ‖e.toContinuousLinearMap‖ *
        (‖χ (w (s, t))‖ + ‖fderivWithin ℝ (χ ∘ w) closedStrip (s, t)‖) := by
      rw [mul_add]
      exact add_le_add (e.toContinuousLinearMap.le_opNorm _)
        (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (‖e.toContinuousLinearMap‖ + 1) * (C * Real.exp (-κ * |s|)) := by
      refine (mul_le_mul_of_nonneg_left hst'.2 (norm_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hC.le (Real.exp_nonneg _))
    _ = _ := by simp only [B, mul_assoc]

/-- Every actual chord end of a positive-arity selected polygon decays
exponentially in every chart centred at that chord start. -/
theorem exists_selectedPolygonEnd_decay (hn : 0 < n)
    (u : Polygon ((Polygon.selectedGeometry G φ a).polygonData n X d)
      (V2.decoratedLabels G ∘ FloerGeometry.sideLabels X)
      ((Polygon.selectedGeometry G φ a).endPaths X x z)) (i : Fin (n + 1))
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Mₛ W ∞)
    (hψ : (Polygon.selectedGeometry G φ a).endPaths X x z i chordStart ∈ ψ.source)
    (hzero : ψ ((Polygon.selectedGeometry G φ a).endPaths X x z i chordStart) = 0) :
    let w := chordFlowRawEnd ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i)
      (u.toFun ∘ (((Polygon.selectedGeometry G φ a).polygonData n X d).endChart i).toFun)
    ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ T,
      w (s, t) ∈ ψ.source ∧ ‖ψ (w (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ w) closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  by_cases hu : n = 1
  · subst n
    have hData : (Polygon.selectedGeometry G φ a).polygonData 1 X d =
        UnaryStrip.polygonData ((Polygon.selectedGeometry G φ a).pairData (X 0) (X 1)) d := by
      rw [Polygon.selectedGeometry_pairData]
      exact selectedPolygonData_unary G φ a X d
    exact exists_cappedSelectedUnaryEnd_decay G φ a X d x z hData u i ψ hψ hzero
  · exact exists_cappedSelectedStableEnd_decay G φ a X d x z (by omega) u i ψ hψ hzero

end Stable
end JainFirst.Unconditional.Extraction.EnergyArea
