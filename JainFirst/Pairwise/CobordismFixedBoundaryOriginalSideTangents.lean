module

public import JainFirst.Pairwise.CobordismFixedBoundaryWeightedSideTangent
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.NativeInterface.V2.Data

/-! The exact lower and upper tangents on the original weighted
compactified strip use the actual curved embeddings. -/

public noncomputable section

open Manifold Metric Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "Square" => ChordInterval × ChordInterval
local instance compactWeightedSideTangentFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} (F : CobordismFixedBoundaryAmbientFrame i u)
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix)

section OneSide

variable {B HJ N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace HJ] {J : ModelWithCorners ℝ B HJ} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HJ N] [IsManifold J ∞ N]

@[expose] def cobordismFixedBoundary_embeddingBrane (j : SmoothEmbedding J I ∞ N M) : BraneData I M where
  modelSpace := B
  chartSpace := HJ
  model := J
  carrier := N
  embedding := j

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] [I.Boundaryless]
  [FiniteDimensional ℝ B] [J.Boundaryless] [IsManifold J ∞ N] in
private theorem compactWeightedTrace_dimension
    (j : SmoothEmbedding J I ∞ N M) (q : Square) (x : N) :
    finrank ℝ ((mfderiv J I j x).range.comap
      (F.frame q).toContinuousLinearMap.toLinearMap) = finrank ℝ B := by
  rw [show (F.frame q).toContinuousLinearMap.toLinearMap = (F.frame q).toLinearEquiv.toLinearMap from rfl,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  exact LinearMap.finrank_range_of_inj (j.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] [I.Boundaryless]
  [FiniteDimensional ℝ B] [J.Boundaryless] [IsManifold J ∞ N] in
private theorem compactWeightedTrace_ambientTangent
    (j : SmoothEmbedding J I ∞ N M) (q : Square) (x : N) (hx : j x = u q) (v : E)
    (hv : v ∈ (mfderiv J I j x).range.comap (F.frame q).toContinuousLinearMap.toLinearMap) :
    ∃ w : TangentSpace J x, F.matrix q v = mfderiv J 𝓘(ℝ, W) (i ∘ j) x w := by
  obtain ⟨w,hw⟩ := hv
  refine ⟨w,?_⟩
  let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
  let a : E := F.frame q v
  have ha : (mfderiv J I j x w : E) = a := hw
  calc
    _ = D (u q) a := F.matrix_eq q v
    _ = D (j x) a := congrArg (fun y : M ↦ D y a) hx.symm
    _ = D (j x) (mfderiv J I j x w) := congrArg (D (j x)) ha.symm
    _ = _ := (mfderiv_comp_apply x (i.contMDiff.mdifferentiableAt (by simp))
      (j.contMDiff.mdifferentiableAt (by simp)) w).symm

end OneSide

variable (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁

omit [FiniteDimensional ℝ W] [IsManifold I ∞ M] [I.Boundaryless] in
/-- On the exact smaller original spatial-chart ball, the weighted frame
reads both native brane tangents, without reparametrizing the boundary. -/
theorem cobordismFixedBoundary_originalWeightedTube_sideTangents
    {δ : ℝ} (hδ : 0 ≤ δ)
    (S : SpatialStripTube I (M := M) δ planes) (hTube : S.compactTube = T.tube)
    {r : ℝ} (hr : r ≤ min S.radius T.radius) :
    let B₀ := cobordismFixedBoundary_embeddingBrane j₀
    let B₁ := cobordismFixedBoundary_embeddingBrane j₁
    (∀ b ∈ S.core, S.fullBoundedValue b ∈ ball 0 r →
      ∀ s v, S.frame b (s,0) v ∈ planes false s ↔ B₀.TangentAt (stripMap (S.map b) (s,0)) v) ∧
    (∀ b ∈ S.core, S.fullBoundedValue b ∈ ball 0 r →
      ∀ s v, S.frame b (s,1) v ∈ planes true s ↔ B₁.TangentAt (stripMap (S.map b) (s,1)) v) := by
  let B₀ := cobordismFixedBoundary_embeddingBrane j₀
  let B₁ := cobordismFixedBoundary_embeddingBrane j₁
  let _ : B₀.model.Boundaryless := inferInstanceAs I₀.Boundaryless
  let _ : B₁.model.Boundaryless := inferInstanceAs I₁.Boundaryless
  let _ : IsManifold B₀.model ∞ B₀.carrier := inferInstanceAs (IsManifold I₀ ∞ N₀)
  let _ : IsManifold B₁.model ∞ B₁.carrier := inferInstanceAs (IsManifold I₁ ∞ N₁)
  have hrS := hr.trans (min_le_left _ _)
  have hrT := hr.trans (min_le_right _ _)
  have hC₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hC₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  refine ⟨?_,?_⟩
  · apply nativeWeightedTube_frame_mem_iff_tangentAt S hδ hrS false B₀ j₀.isSmoothEmbedding
    · intro s
      exact compactWeightedTrace_dimension F j₀ (stripParameter s,chordStart) (h₀ _).choose
    · intro s x hx hrx
      change S.tube ((s,0),x) ∈ range j₀
      rw [← S.compactTube_pullback, hTube, hC₀]
      refine T.lower_exact _ _ (ball_subset_ball hrT hrx) (h₀ _).choose (h₀ _).choose_spec ?_
      exact compactWeightedTrace_ambientTangent F j₀ (stripParameter s,chordStart) (h₀ _).choose
        (h₀ _).choose_spec x hx
  · apply nativeWeightedTube_frame_mem_iff_tangentAt S hδ hrS true B₁ j₁.isSmoothEmbedding
    · intro s
      exact compactWeightedTrace_dimension F j₁ (stripParameter s,chordFinish) (h₁ _).choose
    · intro s x hx hrx
      change S.tube ((s,1),x) ∈ range j₁
      rw [← S.compactTube_pullback, hTube, hC₁]
      refine T.upper_exact _ _ (ball_subset_ball hrT hrx) (h₁ _).choose (h₁ _).choose_spec ?_
      exact compactWeightedTrace_ambientTangent F j₁ (stripParameter s,chordFinish) (h₁ _).choose
        (h₁ _).choose_spec x hx

end JainFirst.Pairwise
