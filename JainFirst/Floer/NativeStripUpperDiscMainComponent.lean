module

public import JainFirst.Floer.NativeStripBoundaryDiscMainComponent
public import JainFirst.Floer.NativeStripUpperBoundaryScaleGlobalDiscClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClassCore

/-!
# Actual upper-disc retained-main class conservation

The genuine holomorphic half-turn transports the explicit body, node and
rectangular neck hypotheses to the checked lower-disc theorem. Integral
end-chain corrections cancel on the difference of the two actual strips,
which have the same complete chord paths. No convergence or exhaustion of
an arbitrary first-bubble sequence is asserted.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The source half-turn preserves the literal compact-square distance. -/
theorem squareHalfTurn_dist (z w : Square) :
    dist (squareHalfTurn z) (squareHalfTurn w) = dist z w := by
  have h (x y : ℝ) : |(1-x)-(1-y)| = |x-y| := by
    rw [show (1-x)-(1-y) = -(x-y) by ring, abs_neg]
  simp only [Prod.dist_eq, squareHalfTurn_apply, Subtype.dist_eq, Real.dist_eq,
    unitInterval.coe_symm_eq, h]

namespace V4

/-- The actual closed exterior of the upper physical cut rectangle. -/
@[expose] def nativeUpperDiscExterior (s a R : ℝ) : Set Square :=
  upperRectangleExterior (stripParameter (s-a*R)) (stripParameter (s+a*R))
    (chordParameter (1-a*R))

/-- The real upper cut is the half-turn of the lower cut with reversed centre. -/
theorem squareHalfTurn_mem_nativeUpperDiscExterior {s a R : ℝ} {z : Square}
    (hz : z ∈ nativeLowerDiscExterior (-s) a R) :
    squareHalfTurn z ∈ nativeUpperDiscExterior s a R := by
  have hl : unitInterval.symm (stripParameter (-s-a*R)) = stripParameter (s+a*R) := by
    rw [symm_stripParameter]
    congr 1
    ring
  have hr : unitInterval.symm (stripParameter (-s+a*R)) = stripParameter (s-a*R) := by
    rw [symm_stripParameter]
    congr 1
    ring
  have ht : unitInterval.symm (chordParameter (a*R)) = chordParameter (1-a*R) :=
    unitInterval.symm_projIcc _
  change ((unitInterval.symm z.1 ≤ stripParameter (s-a*R) ∧ True) ∨
    (stripParameter (s+a*R) ≤ unitInterval.symm z.1 ∧ True)) ∨
    (True ∧ unitInterval.symm z.2 ≤ chordParameter (1-a*R))
  rcases hz with (hz | hz) | hz
  · exact Or.inl (Or.inr ⟨hl ▸ unitInterval.symm_le_symm.2 hz.1, trivial⟩)
  · exact Or.inl (Or.inl ⟨hr ▸ unitInterval.symm_le_symm.2 hz.1, trivial⟩)
  · exact Or.inr ⟨trivial, ht ▸ unitInterval.symm_le_symm.2 hz.2⟩

private theorem upperMain_swap_labels {Y : Type} [TopologicalSpace Y] (A B : Set Y) :
    ∀ i, MapsTo (𝟙 (TopCat.of Y)) (stripLabels B A i) (stripLabels A B (!i)) := by
  intro i
  cases i <;> exact fun _ hx ↦ hx

private theorem upperMain_swap_disc {Y : Type} [TopologicalSpace Y]
    (A B : Set Y) (x : DiscClass B) :
    PolygonClass.map (stripLabels B A) (stripLabels A B) (𝟙 (TopCat.of Y))
      Bool.not (upperMain_swap_labels A B) (lowerNativeDiscLabelClass B A x) =
      upperNativeDiscLabelClass A B x := by
  have h := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of Y) (Y := TopCat.of Y)
      (stripLabels B A) (stripLabels A B) (𝟙 (TopCat.of Y)) Bool.not
      (upperMain_swap_labels A B) false) x
  have hp : PolygonClass.labelPairMap (X := TopCat.of Y) (Y := TopCat.of Y)
      (stripLabels B A) (stripLabels A B) (𝟙 (TopCat.of Y)) Bool.not
      (upperMain_swap_labels A B) false = 𝟙 _ := TopPair.ofSubsetMap_id _
  rw [hp, TopPair.singularHomologyMap_id] at h
  exact h

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

omit [FiniteDimensional ℝ E] [IM.Boundaryless] in
private theorem upperMain_halfTurn_profile (u : Strip P input output) (s a : ℝ) :
    u.halfTurn.complexMap ∘ boundaryAffine false (-s) a =
      u.complexMap ∘ boundaryAffine true s a := by
  funext z
  change stripMap (compactHalfTurnMap u.map)
    (Complex.equivRealProdCLM (boundaryAffine false (-s) a z)) = _
  rw [stripMap_compactHalfTurnMap]
  change stripMap u.map _ = stripMap u.map _
  congr 1
  apply Prod.ext <;> simp [stripHalfTurn_apply, boundaryAffine]; ring

/-- Actual upper-disc class conservation from explicit geometric controls,
with original full chords fixed and positive complex disc orientation. -/
theorem eventually_actualStrip_upperDisc_class_eq_main_add_disc [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₁ = range j)
    (u : ℕ → Strip P input output) (v : Strip P input output)
    (d : HolomorphicDisc IM L₁ (P.complexStructure.freezeSmooth 1))
    (s a : ℕ → ℝ) {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine true (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane)
    (hNode : v.map (stripParameter s₀, 1) = d.val 1)
    (hAway : ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter s₀, 1) → dist ((u n).map z) (v.map z) < η)
    (hNeck : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ nativeUpperDiscExterior (s n) (a n) R₀,
        dist z (stripParameter s₀, 1) < ρ → dist ((u n).map z) (d.val 1) < η) :
    ∀ᶠ n in atTop, (u n).polygonClass = v.polygonClass +
      upperNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₁) := by
  let d' : HolomorphicDisc IM L₁ (P.reverseTime.complexStructure.freezeSmooth 0) :=
    ⟨d.val, by simpa only [StripData.reverseTime_freezeSmooth, sub_zero] using d.property⟩
  have hCentre : squareHalfTurn (stripParameter (-s₀), (0 : CI)) =
      (stripParameter s₀, (1 : CI)) := by
    ext <;> simp [squareHalfTurn_apply, symm_stripParameter]
  have hDist (z : Square) : dist (squareHalfTurn z) (stripParameter s₀, 1) =
      dist z (stripParameter (-s₀), 0) := by
    rw [← hCentre, squareHalfTurn_dist]
  have hConv' : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).halfTurn.complexMap ∘ boundaryAffine false (-s n) (a n))
      (fun z ↦ d'.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
    simpa only [upperMain_halfTurn_profile] using hConv
  have hNode' : v.halfTurn.map (stripParameter (-s₀), 0) = d'.val 1 := by
    change v.map (squareHalfTurn (stripParameter (-s₀), 0)) = d.val 1
    simpa only [hCentre] using hNode
  have hAway' : ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter (-s₀), 0) →
        dist ((u n).halfTurn.map z) (v.halfTurn.map z) < η := by
    intro ρ hρ η hη
    filter_upwards [hAway ρ hρ η hη] with n hn z hz
    exact hn (squareHalfTurn z) (by rwa [hDist])
  have hNeck' : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ nativeLowerDiscExterior (-s n) (a n) R₀,
        dist z (stripParameter (-s₀), 0) < ρ →
          dist ((u n).halfTurn.map z) (d'.val 1) < η := by
    intro η hη
    obtain ⟨ρ, hρ, R₀, hR₀, hN⟩ := hNeck η hη
    refine ⟨ρ, hρ, R₀, hR₀, ?_⟩
    filter_upwards [hN] with n hn z hz hNear
    exact hn (squareHalfTurn z) (squareHalfTurn_mem_nativeUpperDiscExterior hz)
      (by rwa [hDist])
  have hLower := eventually_actualStrip_lowerDisc_class_eq_main_add_disc ret.swap
    hCompact₁ hCompact₀ hω hj hL (fun n ↦ (u n).halfTurn) v.halfTurn d'
    (fun n ↦ -s n) a hs.neg ha ha₀ hConv' hNode' hAway' hNeck'
  filter_upwards [hLower] with n hn
  have hSub : (u n).halfTurn.polygonClass - v.halfTurn.polygonClass =
      lowerNativeDiscLabelClass L₁ L₀ d'.val.relClass := by
    rw [hn]
    abel
  have hRelabel := congrArg
    (fun c ↦ PolygonClass.map (stripLabels L₁ L₀) (stripLabels L₀ L₁)
      (𝟙 (TopCat.of M)) Bool.not (upperMain_swap_labels L₀ L₁) c) hSub
  rw [(u n).halfTurn.polygonClass_eq_signedSquareClass,
    v.halfTurn.polygonClass_eq_signedSquareClass] at hRelabel
  rw [map_sub, signedSquareClass_map, signedSquareClass_map,
    upperMain_swap_disc] at hRelabel
  have hEnd0 : signedSquareEnd (u n).halfTurn.map 0 =
      signedSquareEnd v.halfTurn.map 0 := by
    ext t
    exact ((u n).halfTurn.atOutput t).trans (v.halfTurn.atOutput t).symm
  have hEnd1 : signedSquareEnd (u n).halfTurn.map 1 =
      signedSquareEnd v.halfTurn.map 1 := by
    ext t
    exact ((u n).halfTurn.atInput t).trans (v.halfTurn.atInput t).symm
  have hDifference := signedSquareClass_halfTurn_difference (stripLabels L₀ L₁) true false
    (u n).halfTurn.map v.halfTurn.map (u n).halfTurn.atLower (u n).halfTurn.atUpper
    v.halfTurn.atLower v.halfTurn.atUpper hEnd0 hEnd1
  have hUnrotate (w : Strip P input output) : w.halfTurn.map.comp squareHalfTurn = w.map := by
    ext z
    simp only [ContinuousMap.comp_apply, Strip.halfTurn_map, compactHalfTurnMap_apply,
      squareHalfTurn_apply, unitInterval.symm_symm]
  have hClass : (u n).polygonClass - v.polygonClass =
      upperNativeDiscLabelClass L₀ L₁ d.val.relClass := by
    rw [(u n).polygonClass_eq_signedSquareClass, v.polygonClass_eq_signedSquareClass]
    simpa only [hUnrotate] using hDifference.trans hRelabel
  calc
    (u n).polygonClass = ((u n).polygonClass - v.polygonClass) + v.polygonClass :=
      (sub_add_cancel _ _).symm
    _ = _ := by rw [hClass, add_comm]

end V4
end JainFirst.Floer
