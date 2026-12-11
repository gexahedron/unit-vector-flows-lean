module

public import JainFirst.Pairwise.NativeRetainedCompactOffCentreCovariance
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.Data

/-!
# Both original boundary planes through the actual recovered Gram change

The original compact tube sends every trace-plane fibre point in its
original radius into the literal embedded brane. Its exact dimension and
invertible fibre derivative therefore identify the native brane tangent
at the recovered nonzero point. The current framed preglue already reads
its full brane tangent at zero.

The Gram changes are identified with those same native frame changes on
the closed strip, using only fibrewise differentiation. No smoothness
outside the strip, new trace transport, replacement tube, radius, weight,
brane, recovered state or zero-state substitution is assumed.

Uncompiled source candidate. The pointwise transport accepts a literal
full-brane identity and the same physical point equality. Signed recovery
and cutoff completion are separate applications of these actual laws.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance retainedGramTraceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "I" => sphereProductModel D
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

section ClosedFrames

variable {δ : ℝ} {planes₀ planes₁ : Bool → ℝ → Submodule ℝ (D → R²)}

/-- Only the fibre is differentiated; source-boundary points are allowed. -/
private theorem retained_trace_vertical_closed
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) {x : Fibre}
    (hx : x ∈ ball (0 : Fibre) S.radius) (a : Fibre) :
    vertical (S.ambientShift ι shift) z x a =
      mfderiv I 𝓘(ℝ, Ambient) ι (S.tube (z + (shift, 0), x))
        ((S.tube_frame (z + (shift, 0)) x hx).symm a) := by
  have hz' : z + (shift, 0) ∈ Floer.closedStrip := by
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hz
  have hSmooth : ContMDiffOn 𝓘(ℝ, Fibre) I ∞
      (fun y : Fibre ↦ S.tube (z + (shift, 0), y)) (ball 0 S.radius) :=
    S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
      (fun y hy ↦ ⟨hz', hy⟩)
  have hF : MDifferentiableAt 𝓘(ℝ, Fibre) I
      (fun y : Fibre ↦ S.tube (z + (shift, 0), y)) x :=
    ((hSmooth x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply x
    ((sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)) hF a
  rw [mfderiv_eq_fderiv, ← S.tube_frame_symm (z + (shift, 0)) x hx a] at h
  exact h

private theorem retained_trace_reader_closed
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) {x : Fibre}
    (hx : x ∈ ball (0 : Fibre) S.radius) (a : Fibre) :
    cobordismFixedBoundary_smoothLeftInverse (vertical (S.ambientShift ι shift) z x)
      (mfderiv I 𝓘(ℝ, Ambient) ι (S.tube (z + (shift, 0), x)) a) =
        S.tube_frame (z + (shift, 0)) x hx a := by
  have hinj : Injective (vertical (S.ambientShift ι shift) z x) := by
    intro b c hbc
    rw [retained_trace_vertical_closed S shift hz hx,
      retained_trace_vertical_closed S shift hz hx] at hbc
    exact (S.tube_frame (z + (shift, 0)) x hx).symm.injective
      ((sphereProductInclusion_isImmersion D).mfderiv_injective (by simp) _ hbc)
  have h := retained_trace_vertical_closed S shift hz hx
    (S.tube_frame (z + (shift, 0)) x hx a)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact cobordismFixedBoundary_smoothLeftInverse_left _ hinj _

/-- On the entire closed strip the Gram change is the actual native
frame change at the displayed states, including a nonzero recovered state. -/
theorem retainedCompactGramChange_apply_eq_native_closed
    (S₀ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (S₁ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₁)
    (shift₀ shift₁ : ℝ) (ξ₀ ξ₁ : Point → Fibre) {z : Point}
    (hz : z ∈ Floer.closedStrip)
    (hx₀ : ξ₀ z ∈ ball (0 : Fibre) S₀.radius)
    (hx₁ : ξ₁ z ∈ ball (0 : Fibre) S₁.radius)
    (hPoint : S₀.tube (z + (shift₀, 0), ξ₀ z) =
      S₁.tube (z + (shift₁, 0), ξ₁ z)) (a : Fibre) :
    retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁ z a =
      S₀.tube_frame (z + (shift₀, 0)) (ξ₀ z) hx₀
        ((S₁.tube_frame (z + (shift₁, 0)) (ξ₁ z) hx₁).symm a) := by
  change cobordismFixedBoundary_smoothLeftInverse
    (vertical (S₀.ambientShift ι shift₀) z (ξ₀ z))
    (vertical (S₁.ambientShift ι shift₁) z (ξ₁ z) a) = _
  rw [retained_trace_vertical_closed S₁ shift₁ hz hx₁, ← hPoint]
  exact retained_trace_reader_closed S₀ shift₀ hz hx₀
    ((S₁.tube_frame (z + (shift₁, 0)) (ξ₁ z) hx₁).symm a)

private theorem retained_trace_zero_frame
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    (S.frame 0 z : Fibre ≃L[ℝ] Fibre) =
      S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  simpa only [map_zero] using
    (S.frame_eq_tubeFrame (b := 0) S.zero_mem_region hz)

end ClosedFrames

section OriginalTube

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, D → UnitSphere)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} {C : FixedSphereProductReadout j₀ j₁ v δ Rcut}

private theorem retained_trace_tube_side_mem
    (g : FixedSphereProductReadoutGeometry C) (side : Bool) (s : ℝ) (x : Fibre)
    (hPlane : x ∈ C.planes side s) (hx : x ∈ ball (0 : Fibre) C.tube.radius) :
    C.tube.tube ((s, if side then 1 else 0), x) ∈
      (if side then range j₁ else range j₀) := by
  cases side
  · change C.tube.tube ((s, 0), x) ∈ range j₀
    rw [← C.tube.compactTube_pullback, g.tube_compact_eq]
    change g.physicalCompactTube.tube ((stripParameter s, chordParameter (0 : ℝ)), x) ∈ range j₀
    rw [show chordParameter (0 : ℝ) = chordStart from
      Subtype.ext (by norm_num [projIcc])]
    rw [g.planes_eq_original] at hPlane
    exact compactTube_lower_fibre g.ambientFrame g.physicalCompactTube
      v.atLower v.atUpper s x hPlane (ball_subset_ball g.tube_radius_le_compact hx)
  · change C.tube.tube ((s, 1), x) ∈ range j₁
    rw [← C.tube.compactTube_pullback, g.tube_compact_eq]
    change g.physicalCompactTube.tube ((stripParameter s, chordParameter (1 : ℝ)), x) ∈ range j₁
    rw [show chordParameter (1 : ℝ) = chordFinish from
      Subtype.ext (by norm_num [projIcc])]
    rw [g.planes_eq_original] at hPlane
    exact compactTube_upper_fibre g.ambientFrame g.physicalCompactTube
      v.atLower v.atUpper s x hPlane (ball_subset_ball g.tube_radius_le_compact hx)

private theorem retained_trace_comap_finrank
    {B HJ N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace HJ] {J : ModelWithCorners ℝ B HJ}
    [TopologicalSpace N] [ChartedSpace HJ N]
    (j : SmoothEmbedding J I ∞ N Target) (x : N) (e : Fibre ≃L[ℝ] Fibre) :
    finrank ℝ ((mfderiv J I j x).range.comap e.toContinuousLinearMap.toLinearMap) =
      finrank ℝ B := by
  rw [show e.toContinuousLinearMap.toLinearMap = e.toLinearEquiv.toLinearMap from rfl,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  exact LinearMap.finrank_range_of_inj
    (j.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x)

/-- The original trace plane reads the true brane tangent at any
recovered fibre point in that plane and inside the original radius.
It is not restricted to the centre or to a newly chosen completed state. -/
theorem retainedCompact_tubeFrame_mem_iff_originalTangent
    (g : FixedSphereProductReadoutGeometry C) (side : Bool) (s : ℝ) (x : Fibre)
    (hPlane : x ∈ C.planes side s) (hx : x ∈ ball (0 : Fibre) C.tube.radius) :
    ∀ a : Fibre,
      C.tube.tube_frame (s, if side then 1 else 0) x hx a ∈ C.planes side s ↔
        (if side then cobordismFixedBoundary_embeddingBrane j₁
          else cobordismFixedBoundary_embeddingBrane j₀).TangentAt
          (C.tube.tube ((s, if side then 1 else 0), x)) a := by
  cases side
  · let B := cobordismFixedBoundary_embeddingBrane j₀
    let _ : B.model.Boundaryless := inferInstanceAs I₀.Boundaryless
    let _ : IsManifold B.model ∞ B.carrier := inferInstanceAs (IsManifold I₀ ∞ N₀)
    have hz : ((s, 0) : Point) ∈ Floer.closedStrip := by
      change (0 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨le_rfl, zero_le_one⟩
    have hSmooth : ContMDiffOn 𝓘(ℝ, Fibre) I ∞
        (fun y : Fibre ↦ C.tube.tube ((s, 0), y)) (ball 0 C.tube.radius) :=
      C.tube.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun y hy ↦ ⟨hz, hy⟩)
    have hDim : finrank ℝ (C.planes false s) = finrank ℝ B.modelSpace := by
      rw [g.planes_eq_original]
      simpa only [cobordismFixedBoundaryTracePlanes, Bool.false_eq_true, ite_false] using
        retained_trace_comap_finrank j₀ (v.atLower (stripParameter s)).choose
          (g.ambientFrame.frame (stripParameter s, chordStart))
    have hImage : ∀ y ∈ (C.planes false s : Set Fibre) ∩ ball 0 C.tube.radius,
        C.tube.tube ((s, 0), y) ∈ B.support := by
      intro y hy
      exact retained_trace_tube_side_mem g false s y hy.1 hy.2
    have h := spatialFiberBoundary_tangentAt B j₀.isSmoothEmbedding
      (fun y : Fibre ↦ C.tube.tube ((s, 0), y)) (C.planes false s)
      C.tube.radius hSmooth hImage hDim hPlane hx
      (C.tube.tube_frame (s, 0) x hx).symm
      (ContinuousLinearMap.ext (C.tube.tube_frame_symm (s, 0) x hx))
    simpa only [ContinuousLinearEquiv.symm_symm] using h
  · let B := cobordismFixedBoundary_embeddingBrane j₁
    let _ : B.model.Boundaryless := inferInstanceAs I₁.Boundaryless
    let _ : IsManifold B.model ∞ B.carrier := inferInstanceAs (IsManifold I₁ ∞ N₁)
    have hz : ((s, 1) : Point) ∈ Floer.closedStrip := by
      change (1 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨zero_le_one, le_rfl⟩
    have hSmooth : ContMDiffOn 𝓘(ℝ, Fibre) I ∞
        (fun y : Fibre ↦ C.tube.tube ((s, 1), y)) (ball 0 C.tube.radius) :=
      C.tube.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun y hy ↦ ⟨hz, hy⟩)
    have hDim : finrank ℝ (C.planes true s) = finrank ℝ B.modelSpace := by
      rw [g.planes_eq_original]
      simpa only [cobordismFixedBoundaryTracePlanes, ite_true] using
        retained_trace_comap_finrank j₁ (v.atUpper (stripParameter s)).choose
          (g.ambientFrame.frame (stripParameter s, chordFinish))
    have hImage : ∀ y ∈ (C.planes true s : Set Fibre) ∩ ball 0 C.tube.radius,
        C.tube.tube ((s, 1), y) ∈ B.support := by
      intro y hy
      exact retained_trace_tube_side_mem g true s y hy.1 hy.2
    have h := spatialFiberBoundary_tangentAt B j₁.isSmoothEmbedding
      (fun y : Fibre ↦ C.tube.tube ((s, 1), y)) (C.planes true s)
      C.tube.radius hSmooth hImage hDim hPlane hx
      (C.tube.tube_frame (s, 1) x hx).symm
      (ContinuousLinearMap.ext (C.tube.tube_frame_symm (s, 1) x hx))
    simpa only [ContinuousLinearEquiv.symm_symm] using h

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {input output : C(ChordInterval, D → UnitSphere)}

private theorem retained_trace_zero_tangent
    (Acoeff : FixedCoefficients incl F) {centre : C(Square, Target)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output Acoeff centre)
    (side : Bool) (s : ℝ) :
    ∀ a : Fibre,
      W.tube.tube_frame (s, if side then 1 else 0) 0 (mem_ball_self W.tube.radius_pos) a ∈
          W.planes side s ↔
        (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).TangentAt
          (stripMap (W.tube.map 0) (s, if side then 1 else 0)) a := by
  cases side
  · intro a
    have hz : ((s, 0) : Point) ∈ Floer.closedStrip := by
      change (0 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨le_rfl, zero_le_one⟩
    have h := W.lower_tangent 0 W.tube.zero_mem_core s a
    rw [retained_trace_zero_frame W.tube hz] at h
    exact h
  · intro a
    have hz : ((s, 1) : Point) ∈ Floer.closedStrip := by
      change (1 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨zero_le_one, le_rfl⟩
    have h := W.upper_tangent 0 W.tube.zero_mem_core s a
    rw [retained_trace_zero_frame W.tube hz] at h
    exact h

/-- Both actual Gram maps preserve the original boundary planes at the
recovered nonzero state. The full brane record is matched literally;
support equality alone is not used as tangent-space equality. -/
theorem retainedCompactGramChange_original_boundary_mapsTo
    (g : FixedSphereProductReadoutGeometry C)
    (Acoeff : FixedCoefficients incl F) {centre : C(Square, Target)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output Acoeff centre)
    (side : Bool) (s shift : ℝ) (ξ : Point → Fibre)
    (hPlane : ξ (s, if side then 1 else 0) ∈ C.planes side (s + shift))
    (hx : ξ (s, if side then 1 else 0) ∈ ball (0 : Fibre) C.tube.radius)
    (hPoint : C.tube.tube (((s, if side then 1 else 0) : Point) + (shift, 0),
      ξ (s, if side then 1 else 0)) = stripMap (W.tube.map 0) (s, if side then 1 else 0))
    (hBrane : (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)) =
      (if side then cobordismFixedBoundary_embeddingBrane j₁
        else cobordismFixedBoundary_embeddingBrane j₀)) :
    let z : Point := (s, if side then 1 else 0)
    let zero : Point → Fibre := fun _ ↦ 0
    let M := retainedCompactGramChange W.tube C.tube 0 shift zero ξ
    let N := retainedCompactGramChange C.tube W.tube shift 0 ξ zero
    MapsTo (M z) (C.planes side (s + shift)) (W.planes side s) ∧
      MapsTo (N z) (W.planes side s) (C.planes side (s + shift)) := by
  let z : Point := (s, if side then 1 else 0)
  let zero : Point → Fibre := fun _ ↦ 0
  let M := retainedCompactGramChange W.tube C.tube 0 shift zero ξ
  let N := retainedCompactGramChange C.tube W.tube shift 0 ξ zero
  have hz : z ∈ Floer.closedStrip := by
    cases side
    · change (0 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨le_rfl, zero_le_one⟩
    · change (1 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨zero_le_one, le_rfl⟩
  have hzShift : z + (shift, 0) = (s + shift, if side then 1 else 0) := by
    ext
    · rfl
    · exact add_zero _
  have h0 : (0 : Fibre) ∈ ball 0 W.tube.radius := mem_ball_self W.tube.radius_pos
  have hWpoint : stripMap (W.tube.map 0) z = W.tube.tube (z, 0) := by
    rw [W.tube.stripMap_eq_tube W.tube.zero_mem_region hz]
    simp only [map_zero]
  have hSame : W.tube.tube (z + ((0, 0) : Point), zero z) =
      C.tube.tube (z + (shift, 0), ξ z) := by
    simpa only [Prod.mk_zero_zero, add_zero] using hWpoint.symm.trans hPoint.symm
  let F₀ : Fibre ≃L[ℝ] Fibre := W.tube.tube_frame z 0 h0
  let F₁ : Fibre ≃L[ℝ] Fibre :=
    C.tube.tube_frame (s + shift, if side then 1 else 0) (ξ z) hx
  have hM (a : Fibre) : M z a = F₀ (F₁.symm a) := by
    simpa only [Prod.mk_zero_zero, add_zero, hzShift] using
      retainedCompactGramChange_apply_eq_native_closed W.tube C.tube 0 shift zero ξ hz h0 hx hSame a
  have hN (a : Fibre) : N z a = F₁ (F₀.symm a) := by
    simpa only [Prod.mk_zero_zero, add_zero, hzShift] using
      retainedCompactGramChange_apply_eq_native_closed C.tube W.tube shift 0 ξ zero hz hx h0 hSame.symm a
  have hC := retainedCompact_tubeFrame_mem_iff_originalTangent
    g side (s + shift) (ξ z) hPlane hx
  have hW := retained_trace_zero_tangent Acoeff W side s
  rw [hBrane] at hW
  have hPointC : C.tube.tube ((s + shift, if side then 1 else 0), ξ z) =
      stripMap (W.tube.map 0) z := by
    simpa only [hzShift] using hPoint
  rw [← hPointC] at hW
  constructor
  · intro a ha
    rw [hM]
    apply (hW (F₁.symm a)).2
    apply (hC (F₁.symm a)).1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using ha
  · intro a ha
    rw [hN]
    apply (hC (F₀.symm a)).2
    apply (hW (F₀.symm a)).1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using ha

end OriginalTube
end JainFirst.Pairwise.NativeRelativeContinuationSection
