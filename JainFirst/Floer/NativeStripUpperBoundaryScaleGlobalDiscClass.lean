module

public import JainFirst.Floer.NativeStripBoundaryScaleGlobalDiscClass
public import JainFirst.Floer.StripHalfTurn
public import JainFirst.Floer.SignedSquareHalfTurn
public import JainFirst.Floer.Cards.PolygonMapDisc
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam

/-!
# Exact upper-disc excision from an actual Hamiltonian strip

The holomorphic source half-turn turns the upper profile into the already
proved lower profile for the reversed datum. Both full chord paths reverse.
Their explicit integral-chain corrections cancel only after subtracting the
complement, which retains those same full paths. Relabelling places the
unchanged analytic disc on the original upper label with positive sign.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The exterior of the actual upper rectangular patch, including its seam. -/
def upperRectangleExterior (l h m : CI) : Set Square :=
  (Iic l ×ˢ univ) ∪ (Ici h ×ˢ univ) ∪ (univ ×ˢ Iic m)

/-- Read the native holomorphic upper boundary affine chart in the compact
square, retaining its negative real scale and the original source orientation. -/
def upperSeamSquareRead (s a : ℝ) (z : ℂ) : Square :=
  (stripParameter (boundaryAffine true s a z).re,
    chordParameter (boundaryAffine true s a z).im)

@[simp] theorem compactSquareHalfTurn_eq_squareHalfTurn :
    compactSquareHalfTurn = squareHalfTurn := rfl

@[simp] theorem halfTurn_lowerSeamSquareRead (s a : ℝ) (z : ℂ) :
    squareHalfTurn (V4.lowerSeamSquareRead (-s) a z) = upperSeamSquareRead s a z := by
  apply Prod.ext
  · change unitInterval.symm (stripParameter (boundaryAffine false (-s) a z).re) = _
    rw [symm_stripParameter]
    congr 1
    simp only [boundaryAffine, Bool.false_eq_true, ite_false, ite_true, Complex.add_re,
      Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  · change unitInterval.symm (chordParameter (boundaryAffine false (-s) a z).im) = _
    rw [show ∀ t, unitInterval.symm (chordParameter t) = chordParameter (1-t) from
      unitInterval.symm_projIcc]
    congr 1
    simp [boundaryAffine]

/-- Swap the two actual neighbourhood retracts, without changing their
ambient embedding or either geometric retraction. -/
def SquareNeighborhoodRetracts.swap {M F : Type} [TopologicalSpace M] [TopologicalSpace F]
    {L₀ L₁ : Set M} (T : SquareNeighborhoodRetracts M F L₀ L₁) :
    SquareNeighborhoodRetracts M F L₁ L₀ where
  embedding := T.embedding
  ambientDomain := T.ambientDomain
  ambientOpen := T.ambientOpen
  ambient := T.ambient
  ambient_mem := T.ambient_mem
  ambient_fix := T.ambient_fix
  sideDomain := fun b ↦ T.sideDomain (!b)
  sideOpen := fun b ↦ T.sideOpen (!b)
  side := fun | false => T.side true | true => T.side false
  side_mem := fun | false => T.side_mem true | true => T.side_mem false
  side_fix := fun | false => T.side_fix true | true => T.side_fix false

namespace V4

/-- The original ordinary upper-brane disc class, with its positive
complex orientation, inserted in the original two-label group. -/
def upperNativeDiscLabelClass {Y : Type} [TopologicalSpace Y] (A B : Set Y)
    (x : DiscClass B) : PolygonClass (TopCat.of Y) (stripLabels A B) :=
  PolygonClass.disc (X := TopCat.of Y) (stripLabels A B) true x

private theorem swap_stripLabels_mapsTo {Y : Type} [TopologicalSpace Y] (A B : Set Y) :
    ∀ i, MapsTo (𝟙 (TopCat.of Y)) (stripLabels B A i) (stripLabels A B (!i)) := by
  intro i
  cases i <;> exact fun _ hx ↦ hx

private theorem swap_lowerNativeDiscLabelClass {Y : Type} [TopologicalSpace Y]
    (A B : Set Y) (x : DiscClass B) :
    PolygonClass.map (stripLabels B A) (stripLabels A B) (𝟙 (TopCat.of Y))
        Bool.not (swap_stripLabels_mapsTo A B) (lowerNativeDiscLabelClass B A x) =
      upperNativeDiscLabelClass A B x := by
  have h := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of Y) (Y := TopCat.of Y)
      (stripLabels B A) (stripLabels A B)
      (𝟙 (TopCat.of Y)) Bool.not (swap_stripLabels_mapsTo A B) false) x
  have hp : PolygonClass.labelPairMap (X := TopCat.of Y) (Y := TopCat.of Y)
      (stripLabels B A) (stripLabels A B)
      (𝟙 (TopCat.of Y)) Bool.not (swap_stripLabels_mapsTo A B) false = 𝟙 _ :=
    TopPair.ofSubsetMap_id _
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
private theorem halfTurn_complexProfile (u : Strip P input output) (s a : ℝ) :
    u.halfTurn.complexMap ∘ boundaryAffine false (-s) a =
      u.complexMap ∘ boundaryAffine true s a := by
  funext z
  change stripMap (compactHalfTurnMap u.map)
      (Complex.equivRealProdCLM (boundaryAffine false (-s) a z)) = _
  rw [stripMap_compactHalfTurnMap]
  change stripMap u.map _ = stripMap u.map _
  congr 1
  apply Prod.ext <;> simp [stripHalfTurn_apply, boundaryAffine]; ring

/-- On the selected actual upper boundary-scale branch, the original global
class is the explicit filled complement plus the actual upper disc. Whole
exterior chord paths and the opposite lower boundary are retained exactly.
No equation or limiting class is asserted for the complementary map. -/
theorem exists_eventually_actualStrip_upperDisc_class_difference [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁) (hCompact : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₁ = range j)
    (u : ℕ → Strip P input output)
    (d : HolomorphicDisc IM L₁ (P.complexStructure.freezeSmooth 1))
    (s a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine true (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane) :
    ∃ (r : ℝ) (_hr : 0 < r) (R : ℝ) (_hrR : r < R), ∀ᶠ n in atTop,
      ∃ (g k : C(Square,M)) (hk₀ : ∀ x, k (x,0) ∈ L₀) (hk₁ : ∀ x, k (x,1) ∈ L₁),
        let l := stripParameter (s n-a n*R)
        let h := stripParameter (s n+a n*R)
        let m := chordParameter (1-a n*R)
        (∀ z ∈ Icc l h ×ˢ Ici m, k z = d.val 1) ∧
        (∀ z ∈ upperRectangleExterior l h m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (upperSeamSquareRead (s n) (a n) z) =
            (u n).map (upperSeamSquareRead (s n) (a n) z)) ∧
        (∀ t, k (0,t) = output.val t ∧ k (1,t) = input.val t) ∧
        (∀ x, k (x,0) = (u n).map (x,0)) ∧
        (u n).polygonClass - signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
          upperNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₁) := by
  let d' : HolomorphicDisc IM L₁ (P.reverseTime.complexStructure.freezeSmooth 0) :=
    ⟨d.val, by simpa only [StripData.reverseTime_freezeSmooth, sub_zero] using d.property⟩
  have hConv' : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).halfTurn.complexMap ∘ boundaryAffine false (-s n) (a n))
      (fun z ↦ d'.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
    simpa only [halfTurn_complexProfile] using hConv
  obtain ⟨r,hr,R,hrR,hC⟩ := exists_eventually_actualStrip_lowerDisc_class_difference
    ret.swap hCompact hω hj hL (fun n ↦ (u n).halfTurn) d' (fun n ↦ -s n) a ha ha₀ hConv'
  refine ⟨r,hr,R,hrR,?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨g',k',hk'₀,hk'₁,hI,hO,hCore,hEnds,hOpposite,hClass⟩ := hn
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
  have hSameEnd0 : signedSquareEnd (u n).halfTurn.map 0 = signedSquareEnd k' 0 := by
    ext t
    change (u n).halfTurn.map (chordStart,t) = k' (0,t)
    rw [(u n).halfTurn.atOutput]
    exact (hEnds t).1.symm
  have hSameEnd1 : signedSquareEnd (u n).halfTurn.map 1 = signedSquareEnd k' 1 := by
    ext t
    change (u n).halfTurn.map (chordFinish,t) = k' (1,t)
    rw [(u n).halfTurn.atInput]
    exact (hEnds t).2.symm
  have hRelabel := congrArg
    (fun c ↦ PolygonClass.map (stripLabels L₁ L₀) (stripLabels L₀ L₁)
      (𝟙 (TopCat.of M)) Bool.not (swap_stripLabels_mapsTo L₀ L₁) c) hClass
  rw [(u n).halfTurn.polygonClass_eq_signedSquareClass] at hRelabel
  change PolygonClass.map _ _ _ _ _
      (signedSquareClass (stripLabels L₁ L₀) false true (u n).halfTurn.map
        (u n).halfTurn.atLower (u n).halfTurn.atUpper -
        signedSquareClass (stripLabels L₁ L₀) false true k' hk'₀ hk'₁) = _ at hRelabel
  rw [map_sub, signedSquareClass_map, signedSquareClass_map,
    swap_lowerNativeDiscLabelClass] at hRelabel
  have hDifference := signedSquareClass_halfTurn_difference (stripLabels L₀ L₁) true false
    (u n).halfTurn.map k' (u n).halfTurn.atLower (u n).halfTurn.atUpper hk'₀ hk'₁
    hSameEnd0 hSameEnd1
  have hUnrotate : (u n).halfTurn.map.comp squareHalfTurn = (u n).map := by
    ext z
    simp only [ContinuousMap.comp_apply, Strip.halfTurn_map, compactHalfTurnMap_apply,
      squareHalfTurn_apply, unitInterval.symm_symm]
  have hClass' : (u n).polygonClass -
      signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
        upperNativeDiscLabelClass L₀ L₁ d.val.relClass := by
    rw [(u n).polygonClass_eq_signedSquareClass]
    simpa only [hUnrotate] using hDifference.trans hRelabel
  refine ⟨g,k,hk₀,hk₁,?_,?_,?_,?_,?_,hClass'⟩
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
    simpa only [Strip.halfTurn_map, compactHalfTurnMap, ContinuousMap.comp_apply,
      compactSquareHalfTurn_eq_squareHalfTurn] using hCore z hz hzr
  · intro t
    constructor
    · simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_zero,
        HamiltonianChord.halfTurn_apply, unitInterval.symm_symm] using (hEnds (unitInterval.symm t)).2
    · simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_one,
        HamiltonianChord.halfTurn_apply, unitInterval.symm_symm] using (hEnds (unitInterval.symm t)).1
  · intro x
    simpa only [k, ContinuousMap.comp_apply, squareHalfTurn_apply, unitInterval.symm_zero,
      Strip.halfTurn_map, compactHalfTurnMap_apply, unitInterval.symm_one,
      unitInterval.symm_symm] using hOpposite (unitInterval.symm x)

end V4
end JainFirst.Floer
