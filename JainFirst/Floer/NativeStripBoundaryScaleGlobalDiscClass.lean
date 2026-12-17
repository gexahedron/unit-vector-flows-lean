module

public import JainFirst.Floer.NativeStripBoundaryScaleControlledRectangle
public import JainFirst.Floer.BoundaryScaleRectanglePhysicalClock
public import JainFirst.Floer.BoundaryScaleRectangleOrientedCap
public import JainFirst.Floer.SignedSquareCloseHomotopy
import all JainFirst.Floer.BoundaryScaleRectanglePhysicalClock
import all JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy
import all JainFirst.Floer.NativeStripBoundaryScaleComplement
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripClassCore

/-!
# Exact labelled lower disc excision from an actual Hamiltonian strip

On a genuine extracted lower boundary-scale branch, the original global
integral class equals the geometric continuous complement plus the actual
analytic disc's oriented class. The full vertical traces are matched before
subtracting. Only compact-window convergence is needed to read the disc
factor; no limiting class of the complement is assumed.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- Embed precisely a lower-brane disc class into the actual two-labelled
group, with the ordinary integral relative class supplied before inclusion. -/
@[expose] def lowerNativeDiscLabelClass {Y : Type} [TopologicalSpace Y] (A B : Set Y)
    (x : DiscClass A) : PolygonClass (TopCat.of Y) (stripLabels A B) :=
  have y : DiscClass (stripLabels A B false) := x
  PolygonClass.disc (X := TopCat.of Y) (stripLabels A B) false y

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Reuse the true lower retraction on both sides of the actual cut rectangle.
The upper edge of that rectangle is the lower disc node. -/
def lowerRectangleRetracts {F' : Type} [TopologicalSpace F']
    (T : SquareNeighborhoodRetracts M F' L₀ L₁) :
    SquareNeighborhoodRetracts M F' L₀ L₀ where
  embedding := T.embedding
  ambientDomain := T.ambientDomain
  ambientOpen := T.ambientOpen
  ambient := T.ambient
  ambient_mem := T.ambient_mem
  ambient_fix := T.ambient_fix
  sideDomain := fun _ ↦ T.sideDomain false
  sideOpen := fun _ ↦ T.sideOpen false
  side := fun b ↦ by cases b <;> exact T.side false
  side_mem := fun b ↦ by cases b <;> exact T.side_mem false
  side_fix := fun b ↦ by cases b <;> exact T.side_fix false

/-- The selected original lower bubble branch has the exact global signed
class difference, with the original analytic disc placed on its actual
lower label. The remaining complement is an explicit filled map with
the original whole exterior chords, not a purported solution. -/
theorem exists_eventually_actualStrip_lowerDisc_class_difference [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁) (hCompact : IsCompact L₀)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → Strip P input output)
    (d : HolomorphicDisc IM L₀ (P.complexStructure.freezeSmooth 0))
    (s a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine false (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane) :
    ∃ (r : ℝ) (_hr : 0 < r) (R : ℝ) (_hrR : r < R), ∀ᶠ n in atTop,
      ∃ (g k : C(Square,M)) (hk₀ : ∀ x, k (x,0) ∈ L₀) (hk₁ : ∀ x, k (x,1) ∈ L₁),
        let l := stripParameter (s n-a n*R)
        let b := stripParameter (s n+a n*R)
        let m := chordParameter (a n*R)
        (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (s n) (a n) z) = (u n).map (lowerSeamSquareRead (s n) (a n) z)) ∧
        (∀ t, k (0,t) = output.val t ∧ k (1,t) = input.val t) ∧
        (∀ x, k (x,1) = (u n).map (x,1)) ∧
        (u n).polygonClass - signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
          lowerNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₀) := by
  obtain ⟨ε,hε,hCompare⟩ := (lowerRectangleRetracts ret).exists_pos_fixed_end_homotopy hCompact hCompact
  obtain ⟨r,hr,R,hrR,hS⟩ := exists_eventually_actualStrip_lowerRectSeam_controlled
    hω hj hL u d s a ha ha₀ hConv hε
  have hR : 0 < R := hr.trans hrR
  have hq : d.val 1 ∈ L₀ := d.val.boundary (by simp)
  let L := stripLabels L₀ L₁
  refine ⟨r,hr,R,hrR,?_⟩
  filter_upwards [hS] with n hn
  obtain ⟨ht,g,hg₀,hg₁,hSeam,hEnds,hOpposite,hCore,hClose,hClass⟩ := hn
  let l := stripParameter (s n-a n*R)
  let b := stripParameter (s n+a n*R)
  let m := chordParameter (a n*R)
  have hlb : l ≤ b := (physical_strip_cut_lt (s n) (ha n) hR).le
  have hSide (t : CI) (h : t ≤ m) : g (l,t) = d.val 1 ∧ g (b,t) = d.val 1 := by
    obtain ⟨z₀,z₁,hz₀,hz₁,h₀,h₁⟩ := lowerRectSeam_left_right_read (s n) hR (ha n) ht t h
    exact ⟨(congrArg g h₀).symm.trans (hSeam z₀ hz₀), (congrArg g h₁).symm.trans (hSeam z₁ hz₁)⟩
  have hTop (x : CI) (hx : x ∈ Icc l b) : g (x,m) = d.val 1 := by
    obtain ⟨z,hz,hz'⟩ := lowerRectSeam_top_read (s n) hR (ha n) x hx
    exact (congrArg g hz').symm.trans (hSeam z hz)
  obtain ⟨k,hkIn,hkOut,hk₀,hk₁,hkEnds⟩ := exists_lowerRectangle_complement
    g hg₀ hg₁ hq l b m (fun t h ↦ (hSide t h).1) (fun t h ↦ (hSide t h).2) hTop
  have hkUpper (x : CI) : k (x,1) = (u n).map (x,1) :=
    (hkOut (x,1) (Or.inr ⟨mem_univ _,m.property.2⟩)).trans (hOpposite x)
  obtain ⟨hp₀,hp₁,hDiff⟩ := signedSquareClass_diff_eq_lowerPatchRectangle
    g k hg₀ hg₁ hk₀ hk₁ l b m hlb hq hkOut hkIn hTop
  let G := lowerPhysicalRectangle g (s n) (a n) R
  let D := d.val.boundaryRectangleCap hr.le hrR
  obtain ⟨hLeftPhys,hRightPhys,hTopPhys⟩ := normalizedRectangle_artificial_seam hR
  have hG₀ (x : CI) : G (x,0) ∈ L₀ := by
    change lowerPhysicalRectangle g (s n) (a n) R (x,0) ∈ L₀
    rw [lowerPhysicalRectangle_apply]
    change g (lowerSeamSquareRead (s n) (a n) (⟨rectangleBottom R x, R*((0 : CI) : ℝ)⟩ : ℂ)) ∈ L₀
    rw [lowerSeamSquareRead_pair, Set.Icc.coe_zero, mul_zero, mul_zero,
      show chordParameter 0 = 0 from projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    exact hg₀ _
  have hG₁ (x : CI) : G (x,1) ∈ L₀ := by
    change lowerPhysicalRectangle g (s n) (a n) R (x,1) ∈ L₀
    rw [lowerPhysicalRectangle_apply, hSeam _ (hTopPhys x)]
    exact hq
  have hGL (t : CI) : G (0,t) = d.val 1 := hSeam _ (hLeftPhys t)
  have hGR (t : CI) : G (1,t) = d.val 1 := hSeam _ (hRightPhys t)
  obtain ⟨hD₀,hDupper,hDends⟩ := d.val.boundaryRectangleCap_traces hr.le hrR
  have hD₁ (s' : CI) : D (s',1) ∈ L₀ := (hDupper s').symm ▸ hq
  have hdist (p : Square) : dist (G p) (D p) < ε := by
    change dist (lowerPhysicalRectangle g (s n) (a n) R p) (d.val.boundaryRectangleCap hr.le hrR p) < ε
    rw [lowerPhysicalRectangle_apply]
    change dist (g (lowerSeamSquareRead (s n) (a n) (normalizedBoundaryRectangle R p)))
      (d.val.closedMap (boundaryRectangleTerminal hr.le hrR p)) < ε
    rw [boundaryRectangleTerminal_apply]
    exact hClose _ (normalizedBoundaryRectangle_mem hR.le p) (lowerRectangle_norm_le hR.le p)
  obtain ⟨H,hLower,hUpper,hFixed⟩ := hCompare G D hG₀ hG₁ hD₀ hD₁ hdist
  have hCompareClass : signedSquareClass L false false G hG₀ hG₁ =
      signedSquareClass L false false D hD₀ hD₁ :=
    signedSquareClass_eq_of_fixed_end_homotopy L false false G D hG₀ hG₁ hD₀ hD₁ H
      (signedSquareEnd G 0) (signedSquareEnd G 1) hLower hUpper
      (hFixed 0 fun t ↦ (hGL t).trans (hDends t).1.symm)
      (hFixed 1 fun t ↦ (hGR t).trans (hDends t).2.symm)
  have hPhysical := patchRectangleClass_eq_lowerPhysicalRectangle L false false g (s n)
    (ha n) hR ht hlb hp₀ hp₁ hG₀ hG₁
  have hCap : signedSquareClass L false false D hD₀ hD₁ =
      lowerNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₀) := by
    exact d.val.boundaryRectangleCap_signedClass L false hr.le hrR hD₀ hD₁
  refine ⟨g,k,hk₀,hk₁,hkIn,hkOut,hCore,?_,hkUpper,?_⟩
  · intro t
    exact ⟨(hkEnds t).1.trans (hEnds t).1, (hkEnds t).2.trans (hEnds t).2⟩
  · rw [hClass]
    exact hDiff.trans (hPhysical.trans (hCompareClass.trans hCap))

end JainFirst.Floer.V4
