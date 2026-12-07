module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Pairwise.NativeSelectedContinuationSectionRetainTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Transport a completed spatial tube by a source-dependent family of genuine
target diffeomorphisms, keeping the state space and weight literally unchanged.
The resulting tube and its inverse vertical differential are in the original
physical target, not in auxiliary straightened coordinates. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [MetricSpace M] [ChartedSpace H M]

/-- A fibrewise chart change over the compactified strip. It is not a new
continuation datum and does not change the source coordinates. -/
structure ContinuationTubeGauge where
  action : Square → M ≃ₘ^∞⟮I, I⟯ M
  jointContinuous : Continuous (fun p : Square × M ↦ action p.1 p.2)
  physicalSmooth : ContMDiffOn ((𝓘(ℝ, Point)).prod I) I ∞
    (fun p : Point × M ↦ action (stripParameter p.1.1, chordParameter p.1.2) p.2)
    (closedStrip ×ˢ univ)

variable {I} [IsManifold I ∞ M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

namespace SpatialStripTube

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On the physical tube the new inverse frame is the chain rule for exactly
the old vertical differential followed by the genuine fibre diffeomorphism. -/
def postcomposeContinuationGauge (S : SpatialStripTube I (M := M) δ planes)
    (g : ContinuationTubeGauge I (M := M)) : SpatialStripTube I (M := M) δ planes where
  value := S.value
  value_smooth := S.value_smooth
  radius := S.radius
  radius_pos := S.radius_pos
  tube := fun p ↦ g.action (stripParameter p.1.1, chordParameter p.1.2) (S.tube p)
  compactTube := fun p ↦ g.action p.1 (S.compactTube p)
  compactTube_continuous := g.jointContinuous.comp_continuousOn
    (continuousOn_fst.prodMk S.compactTube_continuous)
  compactTube_pullback w x := congrArg (g.action (stripParameter w.1, chordParameter w.2))
    (S.compactTube_pullback w x)
  tube_smooth := g.physicalSmooth.comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk S.tube_smooth)
    (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
  tube_injective w := fun _ hx _ hy heq ↦
    S.tube_injective w hx hy ((g.action (stripParameter w.1, chordParameter w.2)).injective heq)
  tube_frame w v hv :=
    let d := g.action (stripParameter w.1, chordParameter w.2)
    (d.mfderivToContinuousLinearEquiv (by simp) (S.tube (w, v))).symm.trans (S.tube_frame w v hv)
  tube_frame_symm w v hv a := by
    let d := g.action (stripParameter w.1, chordParameter w.2)
    have hS : ContMDiffOn 𝓘(ℝ, E) I ∞ (fun x ↦ S.tube (w, x)) (ball 0 S.radius) := by
      -- A spatial tube has the chosen vertical differential at every source point,
      -- but joint smoothness is only stipulated on the actual closed strip.
      -- To get the needed fibre differentiability outside it, use the same
      -- compactified source point represented by its clipped transverse coordinate.
      let w' := (w.1, (chordParameter w.2 : ℝ))
      have hw' : w' ∈ closedStrip := (chordParameter w.2).property
      have hw : chordParameter w'.2 = chordParameter w.2 :=
        projIcc_of_mem zero_le_one (chordParameter w.2).property
      have heq : (fun x ↦ S.tube (w, x)) = fun x ↦ S.tube (w', x) := by
        funext x
        rw [← S.compactTube_pullback w x, ← S.compactTube_pullback w' x]
        change S.compactTube ((stripParameter w.1, chordParameter w.2), x) =
          S.compactTube ((stripParameter w.1, chordParameter w'.2), x)
        rw [hw]
      rw [heq]
      exact S.tube_smooth.comp ((contDiff_const (c := w')).prodMk contDiff_id).contMDiff.contMDiffOn
        (fun _ hx ↦ ⟨hw', hx⟩)
    have hd := d.contMDiff.mdifferentiableAt (by simp) (x := S.tube (w, v))
    have ht := ((hS v hv).contMDiffAt (isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
    let L := d.mfderivToContinuousLinearEquiv (by simp) (S.tube (w, v))
    let a' : TangentSpace 𝓘(ℝ, E) v := a
    change L ((S.tube_frame w v hv).symm a) =
      mfderiv 𝓘(ℝ, E) I (d ∘ fun b ↦ S.tube (w, b)) v a'
    calc
      _ = L (mfderiv 𝓘(ℝ, E) I (fun b ↦ S.tube (w, b)) v a') :=
        congrArg L (S.tube_frame_symm w v hv a)
      _ = mfderiv I I d (S.tube (w, v))
          (mfderiv 𝓘(ℝ, E) I (fun b ↦ S.tube (w, b)) v a') :=
        DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe d (by simp)
          (x := S.tube (w, v))) _
      _ = _ := (mfderiv_comp_apply v hd ht a').symm

omit [IsManifold I ∞ M] in
@[simp] theorem postcomposeContinuationGauge_region
    (S : SpatialStripTube I (M := M) δ planes) (g : ContinuationTubeGauge I (M := M)) :
    (S.postcomposeContinuationGauge g).region = S.region := rfl

omit [IsManifold I ∞ M] in
@[simp] theorem postcomposeContinuationGauge_core
    (S : SpatialStripTube I (M := M) δ planes) (g : ContinuationTubeGauge I (M := M)) :
    (S.postcomposeContinuationGauge g).core = S.core := rfl

omit [IsManifold I ∞ M] in
@[simp] theorem postcomposeContinuationGauge_map_apply
    (S : SpatialStripTube I (M := M) δ planes) (g : ContinuationTubeGauge I (M := M))
    (b : StripW1p δ planes 4) (q : Square) :
    (S.postcomposeContinuationGauge g).map b q = g.action q (S.map b q) := rfl

end SpatialStripTube
end JainFirst.NativeInterface.V2

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "ContTarget(" D ")" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "ContModel(" D ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "ContFibre(" D ")" => ((ℂ × (R² × R²)) × (D → R²))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- Move the native chart back to the original comparison track. -/
def taperedContinuationTubeGauge : ContinuationTubeGauge ContModel(D) (M := ContTarget(D)) where
  action := fun q ↦ planarGaugeDiffeomorph W (taperedGaugeClock forward q)
  jointContinuous := (contMDiff_planarGaugeMotion W).continuous.comp
    (((continuous_taperedGaugeClock forward).comp continuous_fst).prodMk continuous_snd)
  physicalSmooth := by
    let τ (z : Point) := taperedGaugeClock forward (stripParameter z.1, chordParameter z.2)
    have hτ : ContMDiffOn ((𝓘(ℝ, Point)).prod ContModel(D)) 𝓘(ℝ) ∞
        (fun p : Point × ContTarget(D) ↦ τ p.1) (closedStrip ×ˢ univ) :=
      (contDiffOn_taperedGaugeClock forward).contMDiffOn.comp contMDiff_fst.contMDiffOn
        (fun _ hz ↦ hz.1)
    exact (contMDiff_planarGaugeMotion W).comp_contMDiffOn
      (hτ.prodMk contMDiff_snd.contMDiffOn)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Build an actual weighted tube about the full moving comparison strip by
one two-sided compact tube and the chart-only inverse of the tapered shear.
The final map is in the physical target, with both original boundary supports
and with every point of both original full chords. -/
theorem exists_planarGauge_movingWeightedTube
    (j₀ : SmoothEmbedding I₀ ContModel(D) ∞ N₀ ContTarget(D)) (j₁ : SmoothEmbedding I₁ ContModel(D) ∞ N₁ ContTarget(D))
    (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K)
    (u : C(Square, ContTarget(D)))
    (frame : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D)
      (planarGaugePullbackCenter W forward u))
    (hu : ContMDiffOn 𝓘(ℝ, Point) ContModel(D) ∞ (stripMap u) closedStrip)
    (hu₀ : ∀ c, u (c, chordStart) ∈ cobordismFixedBoundaryLower (movingProfile W forward c) K)
    (hu₁ : ∀ c, u (c, chordFinish) ∈ range j₁) (δ : ℝ) (hδ : 0 ≤ δ) :
    let v := planarGaugePullbackCenter W forward u
    let i := cobordismFixedBoundary_fullAmbientInclusion D
    ∃ T : CobordismFixedBoundaryCompactTube i j₀ j₁ v frame.matrix,
    ∀ r : ℝ, 0 < r → r ≤ T.radius →
    ∃ (planes : Bool → ℝ → Submodule ℝ ContFibre(D)) (S : SpatialStripTube ContModel(D) (M := ContTarget(D)) δ planes),
      S.radius = r ∧
      (∀ q x, S.compactTube (q, x) =
        planarGaugeMotion W (taperedGaugeClock forward q) (T.tube (q, x))) ∧
      S.map 0 = u ∧
      (∀ b t, S.map b (chordStart, t) = u (chordStart, t) ∧
        S.map b (chordFinish, t) = u (chordFinish, t)) ∧
      ∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈
          cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) K ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁ := by
  dsimp only
  let v := planarGaugePullbackCenter W forward u
  have hv := planarGaugePullbackCenter_smooth W forward u hu
  have hv₀ (c : ChordInterval) : v (c, chordStart) ∈ range j₀ := by
    rw [hj₀]
    exact planarGaugePullbackCenter_lower W forward u c K (hu₀ c)
  have hv₁ (c : ChordInterval) : v (c, chordFinish) ∈ range j₁ := by
    change planarGaugePullbackCenter W forward u (c, chordFinish) ∈ range j₁
    rw [planarGaugePullbackCenter_upper]
    exact hu₁ c
  obtain ⟨C⟩ := exists_cobordismFixedBoundary_compactNativeTube
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ v frame.matrix frame.frame
    frame.matrix_eq hv₀ hv₁
  refine ⟨C, fun r hr hrC ↦ ?_⟩
  obtain ⟨S, hCompact, hRad, hCenter, _, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact
      (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ v frame.matrix frame.frame
      frame.matrix_eq hv₀ hv₁ hv frame.matrix_smooth C r hr hrC δ hδ
  let g : ContinuationTubeGauge ContModel(D) (M := ContTarget(D)) := taperedContinuationTubeGauge W forward
  let T := S.postcomposeContinuationGauge g
  have hpush (q : Square) : g.action q (v q) = u q :=
    planarGaugePullbackCenter_push W forward u q
  refine ⟨_, T, hRad, ?_, ContinuousMap.ext fun q ↦ ?_, ?_, ?_⟩
  · intro q x
    change planarGaugeMotion W (taperedGaugeClock forward q) (S.compactTube (q, x)) = _
    rw [hCompact]
  · rw [show T.map 0 q = _ from S.postcomposeContinuationGauge_map_apply g 0 q, hCenter, hpush]
  · intro b t
    simp only [T, SpatialStripTube.postcomposeContinuationGauge_map_apply, (hEnds b t).1,
      (hEnds b t).2, hpush, and_self]
  · intro b hb s
    obtain ⟨hBottom, hTop⟩ := hSides b (by simpa only [T, SpatialStripTube.postcomposeContinuationGauge_region] using hb) s
    rw [hj₀] at hBottom
    simp only [T, SpatialStripTube.postcomposeContinuationGauge_map_apply]
    have hBot : g.action (stripParameter s, chordStart) (S.map b (stripParameter s, chordStart)) =
        planarGaugeMotion W (movingBoundaryClock forward (stripParameter s))
          (S.map b (stripParameter s, chordStart)) := by
      change planarGaugeMotion W (taperedGaugeClock forward (stripParameter s, chordStart)) _ = _
      simp [taperedGaugeClock]
    have hTopEq : g.action (stripParameter s, chordFinish) (S.map b (stripParameter s, chordFinish)) =
        S.map b (stripParameter s, chordFinish) := planarGaugeMotion_upper W forward _ _
    rw [hBot, hTopEq]
    exact ⟨(planarGaugeMotion_lower_iff W forward _ _ K).2 hBottom, hTop⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
