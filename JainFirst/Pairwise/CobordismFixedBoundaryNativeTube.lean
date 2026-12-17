module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-!
# Weighted native charts at ordinary fixed-boundary cobordism strips

The exact physical differential of the compact tube produces the
existing native spatial value chart. Its weighted space uses the actual
pullbacks of the two literal boundary tangents. The chart preserves both
supports and every point of the two end chords.
-/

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

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

namespace CobordismFixedBoundaryCompactTube

variable (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u A)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Read the actual native vertical manifold derivative by composing
with the literal ambient embedding, not by choosing a new frame. -/
theorem derivative_readout (q : Square) (v : E) (hv : v ∈ ball 0 T.radius) :
    fiberDerivative T.smoothReadout (cobordismFixedBoundaryFeature i u A q, v) =
      (mfderiv I 𝓘(ℝ, W) i (T.tube (q, v))).comp
        (mfderiv 𝓘(ℝ, E) I (fun a ↦ T.tube (q, a)) v) := by
  let f : E → W := fun a ↦ T.smoothReadout (cobordismFixedBoundaryFeature i u A q, a)
  let g : E → M := fun a ↦ T.tube (q, a)
  have he : f =ᶠ[𝓝 v] i ∘ g := by
    filter_upwards [isOpen_ball.mem_nhds hv] with a ha
    exact (T.exact_readout q a ha).symm
  have hs : MDifferentiableAt 𝓘(ℝ, E) I g v :=
    ((T.fiber_smooth q v hv).contMDiffAt (isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
  have hi := i.contMDiff.mdifferentiableAt (by simp) (x := g v)
  have ha := hasFDerivAt_fiberDerivative T.smoothReadout
    (T.readout_smooth.differentiable (by simp) (cobordismFixedBoundaryFeature i u A q, v))
  have hb := mfderiv_comp v hi hs
  rw [mfderiv_eq_fderiv] at hb
  have heD : fderiv ℝ f v = fderiv ℝ (i ∘ g) v := he.fderiv_eq
  exact ha.fderiv.symm.trans (heD.trans hb)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem vertical_mfderiv_injective (q : Square) (v : E) (hv : v ∈ ball 0 T.radius) :
    Injective (mfderiv 𝓘(ℝ, E) I (fun a ↦ T.tube (q, a)) v) := by
  have h := T.readout_deriv_injective q v hv
  rw [T.derivative_readout q v hv] at h
  intro a b hab
  exact h (congrArg (mfderiv I 𝓘(ℝ, W) i (T.tube (q, v))) hab)

/-- The true vertical manifold derivative is invertible on the complete
common tube ball because its ambient readout is injective. -/
def fiberFrame (q : Square) (v : E) (hv : v ∈ ball 0 T.radius) :
    E ≃L[ℝ] TangentSpace I (T.tube (q, v)) := by
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (fun a ↦ T.tube (q, a)) v
  have hL : Injective L := T.vertical_mfderiv_injective q v hv
  let L₀ := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hL, LinearMap.injective_iff_surjective.1 hL⟩).toContinuousLinearEquiv
  exact L₀.trans (tangentSpaceCastModel I (T.tube (q, v))).symm

omit [FiniteDimensional ℝ W] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem fiberFrame_apply (q : Square) (v : E) (hv : v ∈ ball 0 T.radius) (a : E) :
    T.fiberFrame q v hv a = mfderiv 𝓘(ℝ, E) I (fun a ↦ T.tube (q, a)) v a := by
  rw [fiberFrame, ContinuousLinearEquiv.trans_apply]
  rfl

omit [FiniteDimensional ℝ W] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- At the strip itself this differential really is the specified native
tangent frame from which the actual trace planes are read. -/
theorem fiberFrame_atCenter
    (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q))
    (hA : ∀ q v, A q v = mfderiv I 𝓘(ℝ, W) i (u q) (e q v))
    (q : Square) (h0 : (0 : E) ∈ ball 0 T.radius) (a : E) :
    (T.fiberFrame q 0 h0 a : E) = (e q a : E) := by
  have h := T.derivative_readout q 0 h0
  rw [T.center_deriv] at h
  let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
  have ha := DFunLike.congr_fun h a
  change A q a = D (T.tube (q, 0)) (mfderiv 𝓘(ℝ, E) I (fun v ↦ T.tube (q, v)) 0 a) at ha
  rw [← T.fiberFrame_apply q 0 h0 a, T.center_eq] at ha
  apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (u q)
  exact ha.symm.trans (hA q a)

end CobordismFixedBoundaryCompactTube

/-- The weighted boundary trace spaces are the pullbacks of the genuine
stationary lower/upper tangent spaces along the native frame of the strip. -/
def cobordismFixedBoundaryTracePlanes
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q))
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁) : Bool → ℝ → Submodule ℝ E :=
  fun side s ↦
    if side then
      (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose).range.comap
        (e (stripParameter s, chordFinish)).toContinuousLinearMap.toLinearMap
    else
      (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose).range.comap
        (e (stripParameter s, chordStart)).toContinuousLinearMap.toLinearMap

/-- The actual weighted spatial chart preserves the literal curved supports
on both full boundary components and leaves the end faces fixed. -/
theorem exists_cobordismFixedBoundary_nativeWeightedTube
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (A : C(Square, E →L[ℝ] W))
    (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q))
    (hA : ∀ q v, A q v = mfderiv I 𝓘(ℝ, W) i (u q) (e q v))
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (hAs : ContDiffOn ℝ ∞ (fun w : Point ↦ A (stripParameter w.1, chordParameter w.2)) closedStrip)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ S : SpatialStripTube I (M := M) δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u e h₀ h₁),
      S.map 0 = u ∧
      (∀ w a (h0 : (0 : E) ∈ ball 0 S.radius),
        ((S.tube_frame w 0 h0).symm a : E) = (e (stripParameter w.1, chordParameter w.2) a : E)) ∧
      (∀ b t, S.map b (chordStart, t) = u (chordStart, t) ∧ S.map b (chordFinish, t) = u (chordFinish, t)) ∧
      (∀ b ∈ S.region, ∀ s, S.map b (stripParameter s, chordStart) ∈ range j₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁) := by
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube i j₀ j₁ u A e hA h₀ h₁
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u e h₀ h₁
  obtain ⟨value, hvalue, hside⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  let S : SpatialStripTube I (M := M) δ planes :=
    { value := value
      value_smooth := hvalue
      radius := T.radius
      radius_pos := T.radius_pos
      tube := fun p ↦ T.tube ((stripParameter p.1.1, chordParameter p.1.2), p.2)
      compactTube := T.tube
      compactTube_continuous := T.tube_continuous
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := T.physical_smooth hAs hu
      tube_injective := fun z ↦ T.fiber_injective (stripParameter z.1, chordParameter z.2)
      tube_frame := fun z v hv ↦ (T.fiberFrame (stripParameter z.1, chordParameter z.2) v hv).symm
      tube_frame_symm := fun z v hv a ↦ by
        simpa only [ContinuousLinearEquiv.symm_symm] using
          T.fiberFrame_apply (stripParameter z.1, chordParameter z.2) v hv a }
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · exact ContinuousMap.ext fun q ↦ (S.map_zero q).trans (T.center_eq q)
  · intro w a h0
    simpa only [S, ContinuousLinearEquiv.symm_symm] using
      T.fiberFrame_atCenter e hA (stripParameter w.1, chordParameter w.2) h0 a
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
    refine ⟨T.lower_exact _ _ hv₀ x₀ hx₀ ⟨a₀, ?_⟩, T.upper_exact _ _ hv₁ x₁ hx₁ ⟨a₁, ?_⟩⟩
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
