module

public import JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscContinuousExcision
public import JainFirst.Floer.NativeStripUpperBoundaryScaleGlobalDiscClass
import all JainFirst.Floer.NativeStripUpperBoundaryScaleGlobalDiscClass
import all JainFirst.Floer.SignedSquareClassCore

/-!
# Upper boundary-disc excision from continuous complementary squares

A holomorphic half-turn sends the actual signed upper affine chart to
the lower chart. The integral end-chain corrections are cancelled using
the same full paths of the source and complement before relabelling.
No equation is required of either continuous square.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 Floer.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M} {L₀ L₁ : Set M}

/-- The exact upper disc class is removed with positive complex orientation.
The controlled seam and complement preserve the original complete end paths. -/
theorem signed_square_upper_disc_class_excision
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁) (hClosed : IsClosed L₁)
    (hω : form.IsSymplectic) (hJ : form.Tames J) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₁ = range j)
    (u : ℕ → C(Square,M))
    (hu₀ : ∀ n x, u n (x,0) ∈ L₀) (hu₁ : ∀ n x, u n (x,1) ∈ L₁)
    (d : HolomorphicDisc IM L₁ J)
    (s a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ u n (upperSeamSquareRead (s n) (a n) z))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane)
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R), ∀ᶠ n in atTop,
      ∃ (g k : C(Square,M)) (hk₀ : ∀ x, k (x,0) ∈ L₀) (hk₁ : ∀ x, k (x,1) ∈ L₁),
        let l := stripParameter (s n-a n*R)
        let h := stripParameter (s n+a n*R)
        let m := chordParameter (1-a n*R)
        (∀ z ∈ Icc l h ×ˢ Ici m, k z = d.val 1) ∧
        (∀ z ∈ upperRectangleExterior l h m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (upperSeamSquareRead (s n) (a n) z) =
            (u n) (upperSeamSquareRead (s n) (a n) z)) ∧
        (∀ t, k (0,t) = (u n) (0,t) ∧ k (1,t) = (u n) (1,t)) ∧
        (∀ x, k (x,0) = (u n) (x,0)) ∧
        signedSquareClass (stripLabels L₀ L₁) false true (u n) (hu₀ n) (hu₁ n) - signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
          upperNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₁) ∧
        (∀ z : Square, dist (g z) (u n z) < κ) ∧
        (∀ z ∈ upperRectangleExterior l h m, dist (k z) (u n z) < κ) := by
  let v : ℕ → C(Square,M) := fun n ↦ (u n).comp squareHalfTurn
  have hv₀ (n : ℕ) (x : CI) : v n (x,0) ∈ L₁ := by
    simpa only [v, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_zero]
      using hu₁ n (unitInterval.symm x)
  have hv₁ (n : ℕ) (x : CI) : v n (x,1) ∈ L₀ := by
    simpa only [v, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_one]
      using hu₀ n (unitInterval.symm x)
  have hConv' : TendstoLocallyUniformlyOn
      (fun n z ↦ v n (lowerSeamSquareRead (-s n) (a n) z))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
    simpa only [v, ContinuousMap.comp_apply, halfTurn_lowerSeamSquareRead] using hConv
  obtain ⟨r,hr,hRmin,R,hrR,hC⟩ := signed_square_lower_disc_class_excision
    ret.swap hClosed hω hJ hj hL v hv₀ hv₁ d (fun n ↦ -s n) a ha ha₀ hConv' Rmin hκ
  refine ⟨r,hr,hRmin,R,hrR,?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨g',k',hk'₀,hk'₁,hI,hO,hCore,hEnds,hOpposite,hClass,hPerturb,hExterior⟩ := hn
  let g := g'.comp squareHalfTurn
  let k := k'.comp squareHalfTurn
  have hk₀ (x : CI) : k (x,0) ∈ L₀ := by
    simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_zero]
      using hk'₁ (unitInterval.symm x)
  have hk₁ (x : CI) : k (x,1) ∈ L₁ := by
    simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_one]
      using hk'₀ (unitInterval.symm x)
  have hl : unitInterval.symm (stripParameter (s n-a n*R)) = stripParameter (-s n+a n*R) := by
    rw [symm_stripParameter]
    congr 1
    ring
  have hh : unitInterval.symm (stripParameter (s n+a n*R)) = stripParameter (-s n-a n*R) := by
    rw [symm_stripParameter]
    congr 1
    ring
  have hm : unitInterval.symm (chordParameter (1-a n*R)) = chordParameter (a n*R) := by
    rw [show ∀ t, unitInterval.symm (chordParameter t) = chordParameter (1-t) from
      unitInterval.symm_projIcc]
    congr 1
    ring
  have hSameEnd0 : signedSquareEnd (v n) 0 = signedSquareEnd k' 0 := by
    ext t
    exact (hEnds t).1.symm
  have hSameEnd1 : signedSquareEnd (v n) 1 = signedSquareEnd k' 1 := by
    ext t
    exact (hEnds t).2.symm
  have hRelabel := congrArg
    (fun c ↦ PolygonClass.map (stripLabels L₁ L₀) (stripLabels L₀ L₁)
      (𝟙 (TopCat.of M)) Bool.not (swap_stripLabels_mapsTo L₀ L₁) c) hClass
  rw [map_sub, signedSquareClass_map, signedSquareClass_map,
    swap_lowerNativeDiscLabelClass] at hRelabel
  have hDifference := signedSquareClass_halfTurn_difference (stripLabels L₀ L₁) true false
    (v n) k' (hv₀ n) (hv₁ n) hk'₀ hk'₁
    hSameEnd0 hSameEnd1
  have hUnrotate : (v n).comp squareHalfTurn = u n := by
    ext z
    simp only [v, ContinuousMap.comp_apply, squareHalfTurn_involutive]
  have hClass' : signedSquareClass (stripLabels L₀ L₁) false true (u n) (hu₀ n) (hu₁ n) -
      signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
        upperNativeDiscLabelClass L₀ L₁ d.val.relClass := by
    simpa only [hUnrotate] using hDifference.trans hRelabel
  refine ⟨g,k,hk₀,hk₁,?_,?_,?_,?_,?_,hClass',?_,?_⟩
  · intro z hz
    apply hI (squareHalfTurn z)
    rw [squareHalfTurn_apply, ← hh, ← hl, ← hm]
    exact ⟨⟨unitInterval.symm_le_symm.2 hz.1.2,
      unitInterval.symm_le_symm.2 hz.1.1⟩, unitInterval.symm_le_symm.2 hz.2⟩
  · intro z hz
    apply hO (squareHalfTurn z)
    rw [lowerRectangleExterior, squareHalfTurn_apply, ← hh, ← hl, ← hm]
    rcases hz with (hz | hz) | hz
    · exact Or.inl (Or.inr ⟨unitInterval.symm_le_symm.2 hz.1, mem_univ _⟩)
    · exact Or.inl (Or.inl ⟨unitInterval.symm_le_symm.2 hz.1, mem_univ _⟩)
    · exact Or.inr ⟨mem_univ _, unitInterval.symm_le_symm.2 hz.2⟩
  · intro z hz hzr
    change g' (squareHalfTurn (upperSeamSquareRead (s n) (a n) z)) = _
    rw [← halfTurn_lowerSeamSquareRead, squareHalfTurn_involutive]
    simpa only [v, ContinuousMap.comp_apply, halfTurn_lowerSeamSquareRead] using hCore z hz hzr
  · intro t
    constructor
    · simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_zero,
        v, squareHalfTurn_apply, unitInterval.symm_one, unitInterval.symm_zero, unitInterval.symm_symm] using (hEnds (unitInterval.symm t)).2
    · simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_one,
        v, squareHalfTurn_apply, unitInterval.symm_one, unitInterval.symm_zero, unitInterval.symm_symm] using (hEnds (unitInterval.symm t)).1
  · intro x
    simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_zero,
      v, squareHalfTurn_apply, unitInterval.symm_one, unitInterval.symm_symm] using hOpposite (unitInterval.symm x)

  · intro z
    simpa only [g, v, ContinuousMap.comp_apply, squareHalfTurn_involutive]
      using hPerturb (squareHalfTurn z)
  · intro z hz
    have hz' : squareHalfTurn z ∈ lowerRectangleExterior
        (stripParameter (-s n-a n*R)) (stripParameter (-s n+a n*R))
        (chordParameter (a n*R)) := by
      rw [lowerRectangleExterior, squareHalfTurn_apply, ← hh, ← hl, ← hm]
      rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inr ⟨unitInterval.symm_le_symm.2 hz.1, mem_univ _⟩)
      · exact Or.inl (Or.inl ⟨unitInterval.symm_le_symm.2 hz.1, mem_univ _⟩)
      · exact Or.inr ⟨mem_univ _, unitInterval.symm_le_symm.2 hz.2⟩
    simpa only [k, v, ContinuousMap.comp_apply, squareHalfTurn_involutive]
      using hExterior (squareHalfTurn z) hz'

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signed_square_upper_disc_class_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signed_square_upper_disc_class_excision
