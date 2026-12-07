module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Exact tangent-plane transport along the *displaced* physical continuation
chart. The derivative is taken with the actual source point fixed and at
the actual displaced point, not at the central solution or an end model. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Retain the actual source embedding carrier and model under a smooth
target diffeomorphism. -/
def BraneData.continuationGaugeImage (B : BraneData I M) (d : M ≃ₘ^∞⟮I, I⟯ M) :
    BraneData I M := { B with embedding := d ∘ B.embedding }

/-- The actual tangent image is transported by the derivative of the same
source-parametrized diffeomorphism; this applies at any displacement. -/
theorem BraneData.tangentAt_continuationGaugeImage
    (B : BraneData I M) [IsManifold B.model ∞ B.carrier]
    (hB : ContMDiff B.model I ∞ B.embedding) (d : M ≃ₘ^∞⟮I, I⟯ M)
    (x : M) (v : TangentSpace I (d x)) :
    (B.continuationGaugeImage d).TangentAt (d x) v ↔
      B.TangentAt x ((d.mfderivToContinuousLinearEquiv (by simp) x).symm v) := by
  let L := d.mfderivToContinuousLinearEquiv (by simp) x
  have hD (p : M) : Injective (mfderiv I I d p) := by
    intro a b h
    let Lp := d.mfderivToContinuousLinearEquiv (by simp) p
    have he := Diffeomorph.mfderivToContinuousLinearEquiv_coe d (by simp) (x := p)
    exact Lp.injective ((DFunLike.congr_fun he a).trans (h.trans (DFunLike.congr_fun he b).symm))
  have hw : (mfderiv I I d x (L.symm v) : E) = v :=
    (DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe d (by simp) (x := x))
      (L.symm v)).symm.trans (L.apply_symm_apply v)
  exact Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_tangentAt_iff
    B (fun _ ↦ hB.mdifferentiableAt (by simp)) d d.injective
    (fun _ ↦ d.contMDiff.mdifferentiableAt (by simp)) hD rfl hw

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- Use the selected physical displacement map, not a second choice of
frame: its vertical derivative is exactly transport by the same source
slice's diffeomorphism of the original vertical derivative. -/
theorem SpatialStripTube.postcomposeContinuationGauge_tubeFrame_symm_apply
    (S : SpatialStripTube I (M := M) δ planes) (g : ContinuationTubeGauge I (M := M))
    (z : Point) (v : E) (hv : v ∈ ball 0 S.radius) (a : E) :
    let d := g.action (stripParameter z.1, chordParameter z.2)
    (((S.postcomposeContinuationGauge g).tube_frame z v hv).symm a : E) =
      (d.mfderivToContinuousLinearEquiv (by simp) (S.tube (z,v))) ((S.tube_frame z v hv).symm a) := rfl

omit [IsManifold I ∞ M] in
/-- The new physical chart frame is exactly the old inverse vertical derivative
composed with the inverse of the actual coordinate motion at the displaced
point. This is stronger than preserving the boundary-carrier sets. -/
theorem SpatialStripTube.postcomposeContinuationGauge_frameAt_displaced
    (S : SpatialStripTube I (M := M) δ planes) (g : ContinuationTubeGauge I (M := M))
    {b : StripW1p δ planes 4} (hb : b ∈ S.region) {z : Point} (hz : z ∈ Floer.closedStrip) :
    let d := g.action (stripParameter z.1, chordParameter z.2)
    let L := d.mfderivToContinuousLinearEquiv (by simp) (stripMap (S.map b) z)
    ((S.postcomposeContinuationGauge g).frame b z : E ≃L[ℝ] E) =
      (L.symm : E ≃L[ℝ] E).trans (S.frame b z : E ≃L[ℝ] E) := by
  let T := S.postcomposeContinuationGauge g
  have hT : b ∈ T.region := hb
  have hm := S.stripMap_eq_tube hb hz
  change (T.frame b z : E ≃L[ℝ] E) = _
  rw [T.frame_eq_tubeFrame hT hz, S.frame_eq_tubeFrame hb hz, hm]
  rfl

/-- Transfer a genuine boundary trace characterization to the same chart
after applying the actual source-dependent gauge, at the same displacement.
Use the maintained original weighted side theorem for the raw fixed tube. -/
theorem SpatialStripTube.postcomposeContinuationGauge_tangentAt_displaced
    (S : SpatialStripTube I (M := M) δ planes) (g : ContinuationTubeGauge I (M := M))
    {b : StripW1p δ planes 4} (hb : b ∈ S.region) {z : Point} (hz : z ∈ Floer.closedStrip)
    (Q : Submodule ℝ E) (B : BraneData I M) [IsManifold B.model ∞ B.carrier]
    (hB : ContMDiff B.model I ∞ B.embedding)
    (hQ : ∀ v, S.frame b z v ∈ Q ↔ B.TangentAt (stripMap (S.map b) z) v) :
    let d := g.action (stripParameter z.1, chordParameter z.2)
    let T := S.postcomposeContinuationGauge g
    ∀ v : TangentSpace I (stripMap (T.map b) z),
      T.frame b z v ∈ Q ↔ (B.continuationGaugeImage d).TangentAt (stripMap (T.map b) z) v := by
  dsimp only
  intro v
  let T := S.postcomposeContinuationGauge g
  let d := g.action (stripParameter z.1, chordParameter z.2)
  let x := stripMap (S.map b) z
  let L : E ≃L[ℝ] E := d.mfderivToContinuousLinearEquiv (by simp) x
  have hm : stripMap (T.map b) z = d x :=
    S.postcomposeContinuationGauge_map_apply g b (stripParameter z.1, chordParameter z.2)
  have he := S.postcomposeContinuationGauge_frameAt_displaced g hb hz
  change (T.frame b z : E ≃L[ℝ] E) = L.symm.trans (S.frame b z : E ≃L[ℝ] E) at he
  change (T.frame b z : E ≃L[ℝ] E) (v : E) ∈ Q ↔
    (B.continuationGaugeImage d).TangentAt (stripMap (T.map b) z) (v : E)
  rw [he, ContinuousLinearEquiv.trans_apply, hm]
  exact (hQ (L.symm (v : E))).trans
    (B.tangentAt_continuationGaugeImage hB d x (v : E)).symm

end JainFirst.NativeInterface.V2

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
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
  (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)

local notation "TracePlanes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁

/-- The two trace-plane assertions for the very same radius of the raw compact
tube, transported to the original physical chart. The target branes are the
embedded images, so exact equality of embeddings permits later identification. -/
theorem cobordismFixedBoundary_movingWeightedTube_sideTangents
    {δ : ℝ} (hδ : 0 ≤ δ) (S : SpatialStripTube I (M := M) δ TracePlanes)
    (hTube : S.compactTube = T.tube) (hRadius : S.radius ≤ T.radius)
    (g : ContinuationTubeGauge I (M := M)) :
    let T' := S.postcomposeContinuationGauge g
    let lo (s : ℝ) := (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (g.action (stripParameter s, chordStart))
    let hi (s : ℝ) := (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (g.action (stripParameter s, chordFinish))
    (∀ b ∈ T'.core, ∀ s v, T'.frame b (s,0) v ∈ TracePlanes false s ↔
      (lo s).TangentAt (stripMap (T'.map b) (s,0)) v) ∧
    (∀ b ∈ T'.core, ∀ s v, T'.frame b (s,1) v ∈ TracePlanes true s ↔
      (hi s).TangentAt (stripMap (T'.map b) (s,1)) v) := by
  let T' := S.postcomposeContinuationGauge g
  let B₀ := cobordismFixedBoundary_embeddingBrane j₀
  let B₁ := cobordismFixedBoundary_embeddingBrane j₁
  let _ : IsManifold B₀.model ∞ B₀.carrier := inferInstanceAs (IsManifold I₀ ∞ N₀)
  let _ : IsManifold B₁.model ∞ B₁.carrier := inferInstanceAs (IsManifold I₁ ∞ N₁)
  have hB₀ : ContMDiff B₀.model I ∞ B₀.embedding := j₀.contMDiff
  have hB₁ : ContMDiff B₁.model I ∞ B₁.embedding := j₁.contMDiff
  have hSides := cobordismFixedBoundary_originalWeightedTube_sideTangents F T h₀ h₁ hδ S
    hTube (le_min le_rfl hRadius)
  have hCore (b) (hb : b ∈ T'.core) : b ∈ S.core :=
    by simpa only [T', SpatialStripTube.postcomposeContinuationGauge_core] using hb
  have hBall (b) (hb : b ∈ T'.core) : S.fullBoundedValue b ∈ ball 0 S.radius := by
    have hb' := S.core_subset_region (hCore b hb)
    rwa [S.region_eq_fullBoundedValue_preimage] at hb'
  have hC₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hC₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  refine ⟨?_, ?_⟩
  · intro b hb s v
    have hz : (s, (0 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have he := S.postcomposeContinuationGauge_tangentAt_displaced g
      (S.core_subset_region (hCore b hb)) hz (TracePlanes false s) B₀ hB₀
      (hSides.1 b (hCore b hb) (hBall b hb) s) v
    simpa only [hC₀, T'] using he
  · intro b hb s v
    have hz : (s, (1 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have he := S.postcomposeContinuationGauge_tangentAt_displaced g
      (S.core_subset_region (hCore b hb)) hz (TracePlanes true s) B₁ hB₁
      (hSides.2 b (hCore b hb) (hBall b hb) s) v
    simpa only [hC₁, T'] using he

end JainFirst.Pairwise
