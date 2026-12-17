module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-! Compactness of the literal features gives two-sided bounds for the
original vertical frame on a single smaller physical fibre ball. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Square" => ChordInterval × ChordInterval

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

omit [FiniteDimensional ℝ W] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless]
  [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- At every compactified time, the smaller ball has one bound for both
directions of the exact native vertical derivative. -/
theorem CobordismFixedBoundaryCompactTube.exists_uniform_verticalFrameNorm
    {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
    {u : C(Square, M)} {A : C(Square, E →L[ℝ] W)}
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u A)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖) :
    ∃ r > (0 : ℝ), r ≤ T.radius ∧ ∃ C > (0 : ℝ),
      ∀ (q : Square) (v : E), v ∈ ball 0 r → ∀ w : E,
      let L := mfderiv 𝓘(ℝ,E) I (fun a ↦ T.tube (q,a)) v
      ‖tangentSpaceCastModel I (T.tube (q,v)) (L w)‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖tangentSpaceCastModel I (T.tube (q,v)) (L w)‖ := by
  let f := cobordismFixedBoundaryFeature i u A
  have hK : IsCompact (range f) := isCompact_range f.continuous
  have hInj (z : CobordismFixedBoundaryFeatures E W) (hz : z ∈ range f) :
      Injective (fiberDerivative T.smoothReadout (z,0)) := by
    obtain ⟨q,rfl⟩ := hz
    exact T.readout_deriv_injective q 0 (mem_ball_self T.radius_pos)
  obtain ⟨r,hr,C,hC,h⟩ := exists_compact_fiberDerivative_radius T.smoothReadout hK T.readout_smooth hInj
  refine ⟨min r T.radius,lt_min hr T.radius_pos,min_le_right _ _,C,hC,?_⟩
  intro q v hv w L
  have hNorm := (h (f q) (mem_range_self q)).2 v (ball_subset_ball (min_le_left _ _) hv) w
  have hvT : v ∈ ball (0 : E) T.radius := ball_subset_ball (min_le_right r T.radius) hv
  have hD : fiberDerivative T.smoothReadout (f q,v) w =
      mvfderiv I i (T.tube (q,v)) (L w) := by
    exact (DFunLike.congr_fun (T.derivative_readout q v hvT) w).trans
      (mvfderiv_apply_eq_mfderiv_apply i (T.tube (q,v)) (L w)).symm
  have hn : ‖fiberDerivative T.smoothReadout (f q,v) w‖ =
      ‖tangentSpaceCastModel I (T.tube (q,v)) (L w)‖ :=
    (congrArg (fun x : W ↦ ‖x‖) hD).trans (hi (T.tube (q,v)) (L w))
  rw [hn] at hNorm
  exact hNorm

local instance physicalFrameBoundsFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [FiniteDimensional ℝ W] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless]
  [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The uniform two-sided norm estimate transfers to the very same
weighted frame on a smaller open actual state neighborhood. -/
theorem CobordismFixedBoundaryCompactTube.exists_uniform_weightedFrameNorm
    {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
    {u : C(Square, M)} {A : C(Square, E →L[ℝ] W)}
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u A)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes) (hTube : S.compactTube = T.tube) :
    ∃ r > (0 : ℝ), r ≤ S.radius ∧ ∃ C > (0 : ℝ),
      ∀ b, S.fullBoundedValue b ∈ ball 0 r → ∀ z ∈ closedStrip,
        ∀ v : TangentSpace I (stripMap (S.map b) z),
        ‖S.frame b z v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (S.map b) z) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (S.map b) z) v‖ ≤ C * ‖S.frame b z v‖ := by
  obtain ⟨r,hr,_,C,hC,hBounds⟩ := T.exists_uniform_verticalFrameNorm hi
  refine ⟨min r S.radius,lt_min hr S.radius_pos,min_le_right _ _,C,hC,?_⟩
  intro b hb z hz v
  have hb' : b ∈ S.region := by
    rw [S.region_eq_fullBoundedValue_preimage]
    exact ball_subset_ball (min_le_right _ _) hb
  let q := (stripParameter z.1,chordParameter z.2)
  let a := S.value b ⟨z,hz⟩
  have ha : a ∈ ball 0 r := by
    apply mem_ball_zero_iff.mpr
    have he : S.fullBoundedValue b z = a := by
      rw [S.fullBoundedValue_apply]
      exact congrArg (S.value b) (Subtype.ext (closedStripValuePoint_coe hz))
    rw [← he]
    exact ((S.fullBoundedValue b).norm_coe_le_norm z).trans_lt
      ((mem_ball_zero_iff.mp hb).trans_le (min_le_left _ _))
  have hs : (fun x : E ↦ T.tube (q,x)) = fun x ↦ S.tube (z,x) := by
    funext x
    rw [← hTube]
    exact S.compactTube_pullback z x
  let w : E := S.frame b z v
  have h := hBounds q a ha w
  let e := S.tube_frame z a (S.value_ball hb' ⟨z,hz⟩)
  have hDer : (e.symm w : E) = (mfderiv 𝓘(ℝ,E) I (fun x ↦ S.tube (z,x)) a w : E) :=
    S.tube_frame_symm z a (S.value_ball hb' ⟨z,hz⟩) w
  have hE : (S.frame b z : E ≃L[ℝ] E) = e := S.frame_eq_tubeFrame hb' hz
  have hFrame : (mfderiv 𝓘(ℝ,E) I (fun x ↦ T.tube (q,x)) a w : E) = (v : E) := by
    calc
      _ = (mfderiv 𝓘(ℝ,E) I (fun x ↦ S.tube (z,x)) a w : E) :=
        congrArg (fun g : E → M ↦ (mfderiv 𝓘(ℝ,E) I g a w : E)) hs
      _ = (e.symm w : E) := hDer.symm
      _ = (v : E) :=
        (congrArg (fun G : E ≃L[ℝ] E ↦ (G.symm w : E)) hE).symm.trans
          ((S.frame b z).symm_apply_apply v)
  have hcast : tangentSpaceCastModel I (T.tube (q,a))
      (mfderiv 𝓘(ℝ,E) I (fun x ↦ T.tube (q,x)) a w) =
        tangentSpaceCastModel I (stripMap (S.map b) z) v := hFrame
  have hn := congrArg (fun y : E ↦ ‖y‖) hcast
  dsimp only at h
  rw [hn] at h
  exact ⟨h.2,h.1⟩

end JainFirst.Pairwise
