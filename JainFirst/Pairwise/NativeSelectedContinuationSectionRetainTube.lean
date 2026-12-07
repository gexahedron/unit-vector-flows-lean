module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-! Retain the precise compact tube and its finite readout while realizing a
smaller positive radius of its own weighted spatial chart. This prevents
an existential tube selection from being changed after the coefficients have
been constructed. Only the radius is reduced, never the chosen weight. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)
open NativeInterface.V2 (SpatialStripTube ClosedStripDomain exists_growingStrip_vanishingRepresentative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem exists_nativeContinuationWeightedTube_retainingCompact
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (A : C(Square, E →L[ℝ] W))
    (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q))
    (hA : ∀ q v, A q v = mfderiv I 𝓘(ℝ, W) i (u q) (e q v))
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (hAs : ContDiffOn ℝ ∞ (fun w : Point ↦ A (stripParameter w.1, chordParameter w.2)) closedStrip)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u A)
    (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ S : SpatialStripTube I (M := M) δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u e h₀ h₁),
      S.compactTube = T.tube ∧ S.radius = r ∧ S.map 0 = u ∧
      (∀ w a (h0 : (0 : E) ∈ ball 0 S.radius),
        ((S.tube_frame w 0 h0).symm a : E) = (e (stripParameter w.1, chordParameter w.2) a : E)) ∧
      (∀ b t, S.map b (chordStart, t) = u (chordStart, t) ∧ S.map b (chordFinish, t) = u (chordFinish, t)) ∧
      (∀ b ∈ S.region, ∀ s, S.map b (stripParameter s, chordStart) ∈ range j₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁) := by
  have hsub : ball (0 : E) r ⊆ ball 0 T.radius := ball_subset_ball hrT
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u e h₀ h₁
  obtain ⟨value, hvalue, hside⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  let S : SpatialStripTube I (M := M) δ planes :=
    { value := value
      value_smooth := hvalue
      radius := r
      radius_pos := hr
      tube := fun p ↦ T.tube ((stripParameter p.1.1, chordParameter p.1.2), p.2)
      compactTube := T.tube
      compactTube_continuous := T.tube_continuous.mono (prod_mono le_rfl hsub)
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := (T.physical_smooth hAs hu).mono (prod_mono le_rfl hsub)
      tube_injective := fun z ↦ (T.fiber_injective (stripParameter z.1, chordParameter z.2)).mono hsub
      tube_frame := fun z v hv ↦ (T.fiberFrame (stripParameter z.1, chordParameter z.2) v (hsub hv)).symm
      tube_frame_symm := fun z v hv a ↦ by
        simpa only [ContinuousLinearEquiv.symm_symm] using
          T.fiberFrame_apply (stripParameter z.1, chordParameter z.2) v (hsub hv) a }
  refine ⟨S, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact ContinuousMap.ext fun q ↦ (S.map_zero q).trans (T.center_eq q)
  · intro w a h0
    simpa only [S, ContinuousLinearEquiv.symm_symm] using
      T.fiberFrame_atCenter e hA (stripParameter w.1, chordParameter w.2) (hsub h0) a
  · intro b t
    exact ⟨(S.map_at_start b t).trans (T.center_eq _), (S.map_at_finish b t).trans (T.center_eq _)⟩
  · intro b hb s
    have hc₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
    have hc₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
    let z₀ : ClosedStripDomain := ⟨(s, 0), by simp [closedStrip]⟩
    let z₁ : ClosedStripDomain := ⟨(s, 1), by simp [closedStrip]⟩
    have hv₀ := S.value_ball hb z₀
    have hv₁ := S.value_ball hb z₁
    have he₀ := S.stripMap_eq_tube hb z₀.property
    have he₁ := S.stripMap_eq_tube hb z₁.property
    change S.map (b) (stripParameter s, chordParameter 0) =
      T.tube ((stripParameter s, chordParameter 0), S.value b z₀) at he₀
    change S.map (b) (stripParameter s, chordParameter 1) =
      T.tube ((stripParameter s, chordParameter 1), S.value b z₁) at he₁
    rw [hc₀] at he₀
    rw [hc₁] at he₁
    rw [he₀, he₁]
    have hm₀ := hside b false s
    have hm₁ := hside b true s
    simp only [planes, cobordismFixedBoundaryTracePlanes, Bool.false_eq_true, ite_false, ite_true,
      Submodule.mem_comap] at hm₀ hm₁
    obtain ⟨a₀, ha₀⟩ := hm₀
    obtain ⟨a₁, ha₁⟩ := hm₁
    let x₀ := (h₀ (stripParameter s)).choose
    let x₁ := (h₁ (stripParameter s)).choose
    have hx₀ : j₀ x₀ = u (stripParameter s, chordStart) := (h₀ _).choose_spec
    have hx₁ : j₁ x₁ = u (stripParameter s, chordFinish) := (h₁ _).choose_spec
    refine ⟨T.lower_exact _ _ (hsub hv₀) x₀ hx₀ ⟨a₀, ?_⟩, T.upper_exact _ _ (hsub hv₁) x₁ hx₁ ⟨a₁, ?_⟩⟩
    · let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
      let a : E := e (stripParameter s, chordStart) (S.value b z₀)
      have ha' : (mfderiv I₀ I j₀ x₀ a₀ : E) = a := ha₀
      calc
        _ = D (u (stripParameter s, chordStart)) a := hA _ _
        _ = D (j₀ x₀) a := congrArg (fun x : M ↦ D x a) hx₀.symm
        _ = D (j₀ x₀) (mfderiv I₀ I j₀ x₀ a₀) := congrArg (D (j₀ x₀)) ha'.symm
        _ = _ := (mfderiv_comp_apply x₀ (i.contMDiff.mdifferentiableAt (by simp))
          (j₀.contMDiff.mdifferentiableAt (by simp)) a₀).symm
    · let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
      let a : E := e (stripParameter s, chordFinish) (S.value b z₁)
      have ha' : (mfderiv I₁ I j₁ x₁ a₁ : E) = a := ha₁
      calc
        _ = D (u (stripParameter s, chordFinish)) a := hA _ _
        _ = D (j₁ x₁) a := congrArg (fun x : M ↦ D x a) hx₁.symm
        _ = D (j₁ x₁) (mfderiv I₁ I j₁ x₁ a₁) := congrArg (D (j₁ x₁)) ha'.symm
        _ = _ := (mfderiv_comp_apply x₁ (i.contMDiff.mdifferentiableAt (by simp))
          (j₁.contMDiff.mdifferentiableAt (by simp)) a₁).symm

end JainFirst.Pairwise
