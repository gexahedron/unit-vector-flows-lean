module

public import JainFirst.Floer.NativeStripBoundaryScaleComplement
public import JainFirst.Floer.BoundaryScaleLowerPatchClassExcision
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripClassCore

/-!
# Original-minus-complement class on the actual first-disc sequence

All the maps and cut endpoints here are those of the genuine original
lower boundary rescaling. The whole original strip class minus the whole
filled complement is the labelled class of the finite physical rectangle.
This does not yet read that rectangle's cap orientation or identify the
limiting class of the complementary map.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness JainFirst.StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The actual global class difference isolates the actual rectangular
branch of the original lower boundary bubble. No class of either the
rectangle or its complement is assumed. -/
theorem exists_eventually_actualStrip_lowerDiscRectangle_class_difference
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → Strip P input output)
    (d : HolomorphicDisc IM L₀ (P.complexStructure.freezeSmooth 0))
    (s a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine false (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane) :
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ (g k : C(Square,M)) (hk₀ : ∀ x, k (x,0) ∈ L₀) (hk₁ : ∀ x, k (x,1) ∈ L₁),
        let l := stripParameter (s n-a n*r)
        let b := stripParameter (s n+a n*r)
        let m := chordParameter (a n*r)
        ∃ (hlb : l ≤ b)
          (hp₀ : ∀ x, lowerPatchPrism g l b hlb (x,0) ∈ L₀)
          (hp₁ : ∀ x, lowerPatchPrism g l b hlb (x,m) ∈ L₀),
          (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
          (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
          (∀ t, k (0,t) = output.val t ∧ k (1,t) = input.val t) ∧
          (u n).polygonClass - signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
            patchRectangleClass (stripLabels L₀ L₁) false false (lowerPatchPrism g l b hlb) l b 0 m hp₀ hp₁ := by
  obtain ⟨r, hr, hC⟩ := exists_eventually_actualStrip_lowerDiscComplement hω hj hL u d s a ha ha₀ hConv
  have hq : d.val 1 ∈ L₀ := d.val.boundary (by simp)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨g,k,hg₀,hg₁,hInside,hOutside,hLabel,hEnds,_,hClass⟩ := hn
  let l := stripParameter (s n-a n*r)
  let b := stripParameter (s n+a n*r)
  let m := chordParameter (a n*r)
  have hlb : l ≤ b := stripParameter_strictMono.monotone
    (by linarith only [mul_nonneg (ha n).le hr.le])
  have hTop (x : CI) (hx : x ∈ Icc l b) : g (x,m) = d.val 1 :=
    (hOutside (x,m) (Or.inr ⟨mem_univ _,le_rfl⟩)).symm.trans (hInside (x,m) ⟨hx,le_rfl⟩)
  have hk₀ (x : CI) : k (x,0) ∈ L₀ := (hLabel x).1
  have hk₁ (x : CI) : k (x,1) ∈ L₁ := (hLabel x).2
  obtain ⟨hp₀,hp₁,hDiff⟩ := signedSquareClass_diff_eq_lowerPatchRectangle
    g k hg₀ hg₁ hk₀ hk₁ l b m hlb hq hOutside hInside hTop
  exact ⟨g,k,hk₀,hk₁,hlb,hp₀,hp₁,hInside,hOutside,hEnds, (congrArg (fun z ↦ z - _) hClass).trans hDiff⟩

end JainFirst.Floer.V4
