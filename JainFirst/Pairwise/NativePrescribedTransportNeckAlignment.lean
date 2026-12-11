module

public import JainFirst.Pairwise.NativePrescribedTransportFrameGauge
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
import all JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube
import all JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Constant neck alignments for the literal prescribed endpoint transports

The two constant coordinate maps are computed from the actual ambient
frames at the point corresponding to the original endpoint midpoint.
The original preglue certificate identifies that physical point exactly.
The retained rotation formula then propagates the same coordinate maps
throughout the entire exterior region.

The one norm bound is chosen before the neck length from the compact
families of full-rank rotation matrices.  It is not inferred from an
interior compactification or from weighted translation.  The derivative
identities below follow from equality on a neighborhood in the strict
exterior region, not merely equality at one point.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)
open JainFirst.Unconditional.StageGluing.Frames.Transport
  (transpose_mul_self_of_mem stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint

section MatrixFacts

variable {D : Type} [Fintype D]

/-- All rotation-readout matrices at one fixed physical base form a
compact injective family, including both compactified ends. -/
private theorem exists_rotationReadout_normBounds (p : D → UnitSphere) :
    ∃ B : ℝ, 0 < B ∧ ∀ Ms ∈ rotationFamilies D, ∀ v : D → R²,
      ‖RotationField.readMap p Ms v‖ ≤ B * ‖v‖ ∧
        ‖v‖ ≤ B * ‖RotationField.readMap p Ms v‖ := by
  let a := RotationField.readMap p
  let b (Ms : D → M₃) := cobordismFixedBoundary_smoothLeftInverse (a Ms)
  have hInjective (Ms : D → M₃) (hMs : Ms ∈ rotationFamilies D) : Injective (a Ms) := by
    intro v w hvw
    have hFeature : rotationFeature p ((0 : ℝ), Ms) ∈ rotationFeatures p :=
      ⟨(0, Ms), ⟨⟨le_rfl, zero_le_one⟩, hMs⟩, rfl⟩
    obtain ⟨x, _, e, he⟩ := actualFrameFeature_rotationFeature p hFeature
    apply e.injective
    apply (cobordismFixedBoundary_sphereProductInclusion D).isSmoothEmbedding.isImmersion.mfderiv_injective
      (by simp) x
    exact (he v).symm.trans (hvw.trans (he w))
  have haK : IsCompact (a '' rotationFamilies D) :=
    isCompact_rotationFamilies.image a.continuous
  have hbContinuous : ContinuousOn b (rotationFamilies D) :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.continuousOn.comp
      a.continuous.continuousOn hInjective
  have hbK : IsCompact (b '' rotationFamilies D) :=
    isCompact_rotationFamilies.image_of_continuousOn hbContinuous
  obtain ⟨BA, hBA⟩ := haK.isBounded.subset_closedBall (0 : (D → R²) →L[ℝ] (D → Vec3))
  obtain ⟨BB, hBB⟩ := hbK.isBounded.subset_closedBall (0 : (D → Vec3) →L[ℝ] (D → R²))
  let B : ℝ := max 1 (max BA BB)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : BA ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBBound : BB ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro Ms hMs v
  have ha : ‖a Ms‖ ≤ B :=
    (mem_closedBall_zero_iff.mp (hBA (mem_image_of_mem a hMs))).trans hAB
  have hb : ‖b Ms‖ ≤ B :=
    (mem_closedBall_zero_iff.mp (hBB (mem_image_of_mem b hMs))).trans hBBound
  refine ⟨((a Ms).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg v)), ?_⟩
  calc
    ‖v‖ = ‖b Ms (a Ms v)‖ := congrArg norm
      (cobordismFixedBoundary_smoothLeftInverse_left (a Ms) (hInjective Ms hMs) v).symm
    _ ≤ ‖b Ms‖ * ‖a Ms v‖ := (b Ms).le_opNorm _
    _ ≤ B * ‖a Ms v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- Two actual ambient frames at the same physical point have mutually
inverse Gram coordinate changes.  No image equality is postulated. -/
private theorem ambientAnchor_changes
    {m n : C(Square, D → UnitSphere)}
    (F : CobordismFixedBoundaryAmbientFrame
      (cobordismFixedBoundary_sphereProductInclusion D) m)
    (G : CobordismFixedBoundaryAmbientFrame
      (cobordismFixedBoundary_sphereProductInclusion D) n)
    (q r : Square) (hpoint : m q = n r) :
    let A := (cobordismFixedBoundary_smoothLeftInverse (F.matrix q)).comp (G.matrix r)
    let B := (cobordismFixedBoundary_smoothLeftInverse (G.matrix r)).comp (F.matrix q)
    (∀ v, F.matrix q (A v) = G.matrix r v) ∧
      (∀ v, G.matrix r (B v) = F.matrix q v) ∧
      (∀ v, B (A v) = v) ∧ (∀ v, A (B v) = v) := by
  let A := (cobordismFixedBoundary_smoothLeftInverse (F.matrix q)).comp (G.matrix r)
  let B := (cobordismFixedBoundary_smoothLeftInverse (G.matrix r)).comp (F.matrix q)
  have hFG (v : D → R²) :
      F.matrix q ((F.frame q : (D → R²) ≃L[ℝ] (D → R²)).symm
        ((G.frame r : (D → R²) ≃L[ℝ] (D → R²)) v)) = G.matrix r v := by
    rw [F.matrix_eq, G.matrix_eq, ContinuousLinearEquiv.apply_symm_apply]
    change mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3)
      (cobordismFixedBoundary_sphereProductInclusion D) (m q) (G.frame r v : D → R²) =
        mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3)
          (cobordismFixedBoundary_sphereProductInclusion D) (n r) (G.frame r v : D → R²)
    rw [hpoint]
  have hGF (v : D → R²) :
      G.matrix r ((G.frame r : (D → R²) ≃L[ℝ] (D → R²)).symm
        ((F.frame q : (D → R²) ≃L[ℝ] (D → R²)) v)) = F.matrix q v := by
    rw [G.matrix_eq, F.matrix_eq, ContinuousLinearEquiv.apply_symm_apply]
    change mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3)
      (cobordismFixedBoundary_sphereProductInclusion D) (n r) (F.frame q v : D → R²) =
        mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3)
          (cobordismFixedBoundary_sphereProductInclusion D) (m q) (F.frame q v : D → R²)
    rw [hpoint]
  have hA (v : D → R²) : F.matrix q (A v) = G.matrix r v := by
    change F.matrix q
      (cobordismFixedBoundary_smoothLeftInverse (F.matrix q) (G.matrix r v)) = G.matrix r v
    rw [← hFG v]
    exact congrArg (F.matrix q)
      (cobordismFixedBoundary_smoothLeftInverse_left (F.matrix q) (F.matrix_injective q) _)
  have hB (v : D → R²) : G.matrix r (B v) = F.matrix q v := by
    change G.matrix r
      (cobordismFixedBoundary_smoothLeftInverse (G.matrix r) (F.matrix q v)) = F.matrix q v
    rw [← hGF v]
    exact congrArg (G.matrix r)
      (cobordismFixedBoundary_smoothLeftInverse_left (G.matrix r) (G.matrix_injective r) _)
  refine ⟨hA, hB, ?_, ?_⟩
  · intro v
    change cobordismFixedBoundary_smoothLeftInverse (G.matrix r) (F.matrix q (A v)) = v
    rw [hA]
    exact cobordismFixedBoundary_smoothLeftInverse_left (G.matrix r) (G.matrix_injective r) v
  · intro v
    change cobordismFixedBoundary_smoothLeftInverse (F.matrix q) (G.matrix r (B v)) = v
    rw [hB]
    exact cobordismFixedBoundary_smoothLeftInverse_left (F.matrix q) (F.matrix_injective q) v

/-- A common invertible left rotation may be cancelled at the anchor and
then replaced by every other actual left rotation. -/
private theorem rotationReadout_change_leftFactor
    (p q : D → UnitSphere) (M₀ M A B : D → M₃)
    (hM₀ : ∀ d, M₀ d ∈ SO₃) (C : (D → R²) →L[ℝ] (D → R²))
    (hAnchor :
      (RotationField.readMap p (fun d ↦ M₀ d * A d)).comp C =
        RotationField.readMap q (fun d ↦ M₀ d * B d)) :
    (RotationField.readMap p (fun d ↦ M d * A d)).comp C =
      RotationField.readMap q (fun d ↦ M d * B d) := by
  apply ContinuousLinearMap.ext
  intro v
  funext d
  apply ofLp_injective (p := 2)
  have h := congrArg (fun L : ((D → R²) →L[ℝ] (D → Vec3)) ↦ ofLp (L v d)) hAnchor
  change ofLp (continuationRetainedReadRotation (p d) (M₀ d * A d) ((C v) d)) =
    ofLp (continuationRetainedReadRotation (q d) (M₀ d * B d) (v d)) at h
  simp only [continuationRetainedReadRotation_apply, ← Matrix.mulVec_mulVec] at h
  have hBase : A d *ᵥ sphereRawTangent (p d) ((C v) d) =
      B d *ᵥ sphereRawTangent (q d) (v d) := by
    have hh := congrArg (fun a : Fin 3 → ℝ ↦ (M₀ d)ᵀ *ᵥ a) h
    rw [Matrix.mulVec_mulVec (A d *ᵥ sphereRawTangent (p d) ((C v) d))
        (M₀ d)ᵀ (M₀ d),
      Matrix.mulVec_mulVec (B d *ᵥ sphereRawTangent (q d) (v d))
        (M₀ d)ᵀ (M₀ d)] at hh
    simpa only [transpose_mul_self_of_mem (hM₀ d), Matrix.one_mulVec] using hh
  change ofLp (continuationRetainedReadRotation (p d) (M d * A d) ((C v) d)) =
    ofLp (continuationRetainedReadRotation (q d) (M d * B d) (v d))
  simp only [continuationRetainedReadRotation_apply, ← Matrix.mulVec_mulVec]
  rw [hBase]

end MatrixFacts

section PrescribedMatrix

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {coordinates : ChordFlowCoordinates P L₀ L₁ γ V}

private theorem prescribedPhysicalFrame_matrix_strip
    (flow : ChordRotationFlow coordinates) (m : C(Square, D → UnitSphere))
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC m) d))
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripMap (flow.prescribedPhysicalRotationField m Tu).ambientFrame.matrix z =
      RotationField.readMap (m (mid, mid)) (fun d ↦ flow.rot d z.2 *
        stripMap (Tu d).matrix z * (flow.rot d (mid : ℝ))ᵀ) := by
  change (flow.prescribedPhysicalRotationField m Tu).ambientFrame.matrix
    (stripParameter z.1, chordParameter z.2) = _
  rw [RotationField.ambientFrame_matrix, ← RotationField.readMap_apply]
  congr 1
  funext d
  change flow.rot d (chordParameter z.2 : ℝ) *
      (Tu d).matrix (stripParameter z.1, chordParameter z.2) *
      (flow.rot d (mid : ℝ))ᵀ =
    flow.rot d z.2 * stripMap (Tu d).matrix z * (flow.rot d (mid : ℝ))ᵀ
  change z.2 ∈ Icc (0 : ℝ) 1 at hz
  rw [show (chordParameter z.2 : ℝ) = z.2 from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz), stripMap]

end PrescribedMatrix

section Breaking

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {coordinates : ChordFlowCoordinates P L₀ L₁ x.val V}

namespace NegativeCompactFrames

variable {input : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}

/-- The literal negative endpoint transport has constant mutually inverse
coordinate alignments with every retained exterior frame.  The uniform
bound is fixed before R.  Neighborhood equalities retain the full
derivatives on the strict exterior region. -/
theorem exists_prescribedTransport_neckAlignment
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u) :
    let U := (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame
    ∃ B : ℝ, 0 < B ∧ ∀ R (hR : T.start ≤ R),
      let G := (T.spliced.field R (T.spliced_le R hR)).ambientFrame
      let anchor : Point := (-R, (mid : ℝ))
      ∃ toEndpoint toPreglue : (D → R²) →L[ℝ] (D → R²),
        toEndpoint =
          (cobordismFixedBoundary_smoothLeftInverse (U.matrix (mid, mid))).comp
            (stripMap G.matrix anchor) ∧
        toPreglue =
          (cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix anchor)).comp
            (U.matrix (mid, mid)) ∧
        (∀ v, toPreglue (toEndpoint v) = v) ∧
        (∀ v, toEndpoint (toPreglue v) = v) ∧
        ‖toEndpoint‖ ≤ B ∧ ‖toPreglue‖ ≤ B ∧
        (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 2) - 1 →
          (stripMap U.matrix (z + (R, 0))).comp toEndpoint = stripMap G.matrix z ∧
          (stripMap G.matrix z).comp toPreglue = stripMap U.matrix (z + (R, 0))) ∧
        (∀ z ∈ Floer.openStrip, z.1 < -(R / 2) - 1 →
          ((fun q : Point ↦ stripMap G.matrix q) =ᶠ[𝓝 z]
            fun q ↦ (stripMap U.matrix (q + (R, 0))).comp toEndpoint) ∧
          fderiv ℝ (fun q : Point ↦ stripMap G.matrix q) z =
            fderiv ℝ (fun q : Point ↦
              (stripMap U.matrix (q + (R, 0))).comp toEndpoint) z ∧
          ((fun q : Point ↦ stripMap U.matrix (q + (R, 0))) =ᶠ[𝓝 z]
            fun q ↦ (stripMap G.matrix q).comp toPreglue) ∧
          fderiv ℝ (fun q : Point ↦ stripMap U.matrix (q + (R, 0))) z =
            fderiv ℝ (fun q : Point ↦ (stripMap G.matrix q).comp toPreglue) z) := by
  let RF := T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu
  let U := RF.ambientFrame
  obtain ⟨BU, hBU, hUBounds⟩ := exists_rotationReadout_normBounds (u.map (mid, mid))
  obtain ⟨BW, hBW, hWBounds⟩ := exists_rotationReadout_normBounds (w.map (mid, mid))
  refine ⟨BU * BW, mul_pos hBU hBW, ?_⟩
  intro R hR
  let RG := T.spliced.field R (T.spliced_le R hR)
  let G := RG.ambientFrame
  let anchor : Point := (-R, (mid : ℝ))
  let qAnchor : Square := (stripParameter anchor.1, chordParameter anchor.2)
  let toEndpoint := (cobordismFixedBoundary_smoothLeftInverse (U.matrix (mid, mid))).comp
    (G.matrix qAnchor)
  let toPreglue := (cobordismFixedBoundary_smoothLeftInverse (G.matrix qAnchor)).comp
    (U.matrix (mid, mid))
  have hMid : chordParameter (mid : ℝ) = mid :=
    projIcc_of_mem zero_le_one (mid : ChordInterval).property
  have hAnchorClosed : anchor ∈ Floer.closedStrip := by
    change (mid : ℝ) ∈ Icc (0 : ℝ) 1
    exact (mid : ChordInterval).property
  have hR4 : 4 ≤ R := T.preglue_at.four_le.trans hR
  have hAnchorRegion : anchor.1 ≤ -(R / 2) - 1 := by
    dsimp only [anchor]
    linarith
  have hPoint : negativeBreakingPreglue coordinates w u R qAnchor = u.map (mid, mid) := by
    have h := (T.preglue_at.at_length R hR).beyond anchor hAnchorClosed hAnchorRegion
    simpa only [stripMap, qAnchor, anchor,
      Prod.fst_add, Prod.snd_add, neg_add_cancel, add_zero, stripParameter_zero, hMid] using h
  obtain ⟨hEndAnchor, hPreglueAnchor, hInv, hInv'⟩ :=
    ambientAnchor_changes U G (mid, mid) qAnchor hPoint.symm
  have hU (v : D → R²) :
      ‖U.matrix (mid, mid) v‖ ≤ BU * ‖v‖ ∧
        ‖v‖ ≤ BU * ‖U.matrix (mid, mid) v‖ := by
    have h := hUBounds (RF.matrixMap (mid, mid))
      (fun d ↦ RF.orthogonal d (mid, mid)) v
    simpa only [U, RotationField.ambientFrame_matrix, ← RotationField.readMap_apply] using h
  have hG (v : D → R²) :
      ‖G.matrix qAnchor v‖ ≤ BW * ‖v‖ ∧
        ‖v‖ ≤ BW * ‖G.matrix qAnchor v‖ := by
    have h := hWBounds (RG.matrixMap qAnchor) (fun d ↦ RG.orthogonal d qAnchor) v
    simpa only [G, RG, RotationField.ambientFrame_matrix,
      T.preglue_mid R hR, ← RotationField.readMap_apply] using h
  have hToEnd : ‖toEndpoint‖ ≤ BU * BW := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBU.le hBW.le)
    intro v
    calc
      ‖toEndpoint v‖ ≤ BU * ‖U.matrix (mid, mid) (toEndpoint v)‖ :=
        (hU (toEndpoint v)).2
      _ = BU * ‖G.matrix qAnchor v‖ := by rw [hEndAnchor]
      _ ≤ BU * (BW * ‖v‖) := mul_le_mul_of_nonneg_left (hG v).1 hBU.le
      _ = (BU * BW) * ‖v‖ := by ring
  have hToPreglue : ‖toPreglue‖ ≤ BU * BW := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBU.le hBW.le)
    intro v
    calc
      ‖toPreglue v‖ ≤ BW * ‖G.matrix qAnchor (toPreglue v)‖ :=
        (hG (toPreglue v)).2
      _ = BW * ‖U.matrix (mid, mid) v‖ := by rw [hPreglueAnchor]
      _ ≤ BW * (BU * ‖v‖) := mul_le_mul_of_nonneg_left (hU v).1 hBW.le
      _ = (BU * BW) * ‖v‖ := by ring
  let A₀ : D → M₃ := fun d ↦ (T.flow.rot d (mid : ℝ))ᵀ
  let L : D → M₃ := T.spliced.leftAlign R (T.spliced_le R hR)
  let M (z : Point) (d : D) : M₃ :=
    T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix (z + (R, 0))
  let M₀ := M anchor
  have hM₀ (d : D) : M₀ d ∈ SO₃ :=
    Submonoid.mul_mem _ (T.flow.mem d anchor.2)
      (by
        simpa only [stripMap] using
          ((T.spliced.Tu d).orthogonal
            (stripParameter (anchor + (R, 0)).1, chordParameter (anchor + (R, 0)).2)))
  have hUMatrix (z : Point) (hz : z ∈ Floer.closedStrip) :
      stripMap U.matrix (z + (R, 0)) =
        RotationField.readMap (u.map (mid, mid)) (fun d ↦ M z d * A₀ d) := by
    have hz' : z + (R, (0 : ℝ)) ∈ Floer.closedStrip := by
      change z.2 + 0 ∈ Icc (0 : ℝ) 1
      change z.2 ∈ Icc (0 : ℝ) 1 at hz
      simpa only [add_zero] using hz
    have h := prescribedPhysicalFrame_matrix_strip T.flow u.map T.spliced.Tu hz'
    change stripMap U.matrix (z + (R, 0)) =
      RotationField.readMap (u.map (mid, mid)) (fun d ↦
        T.flow.rot d (z.2 + 0) * stripMap (T.spliced.Tu d).matrix (z + (R, 0)) *
          (T.flow.rot d (mid : ℝ))ᵀ) at h
    simpa only [add_zero] using h
  have hGMatrix (z : Point) (hz : z ∈ Floer.closedStrip) (hzR : z.1 ≤ -(R / 2) - 1) :
      stripMap G.matrix z =
        RotationField.readMap (w.map (mid, mid)) (fun d ↦ M z d * L d) := by
    change G.matrix (stripParameter z.1, chordParameter z.2) = _
    rw [RotationField.ambientFrame_matrix, T.preglue_mid R hR, ← RotationField.readMap_apply]
    congr 1
    funext d
    simpa only [RG, RotationField.matrixMap, ContinuousMap.coe_mk, M, L, stripMap,
      Prod.fst_add, Prod.snd_add, add_zero] using
      T.frame_beyond R hR d z hz hzR
  have hUAnchor :
      U.matrix (mid, mid) =
        RotationField.readMap (u.map (mid, mid)) (fun d ↦ M₀ d * A₀ d) := by
    simpa only [stripMap, anchor, Prod.fst_add, Prod.snd_add, neg_add_cancel,
      add_zero, stripParameter_zero, hMid] using hUMatrix anchor hAnchorClosed
  have hGAnchor :
      G.matrix qAnchor =
        RotationField.readMap (w.map (mid, mid)) (fun d ↦ M₀ d * L d) :=
    hGMatrix anchor hAnchorClosed hAnchorRegion
  have hAnchorMatrix :
      (RotationField.readMap (u.map (mid, mid)) (fun d ↦ M₀ d * A₀ d)).comp toEndpoint =
        RotationField.readMap (w.map (mid, mid)) (fun d ↦ M₀ d * L d) := by
    rw [← hUAnchor, ← hGAnchor]
    exact ContinuousLinearMap.ext hEndAnchor
  have hMatrices (z : Point) (hz : z ∈ Floer.closedStrip) (hzR : z.1 ≤ -(R / 2) - 1) :
      (stripMap U.matrix (z + (R, 0))).comp toEndpoint = stripMap G.matrix z ∧
        (stripMap G.matrix z).comp toPreglue = stripMap U.matrix (z + (R, 0)) := by
    have hFirst :
        (stripMap U.matrix (z + (R, 0))).comp toEndpoint = stripMap G.matrix z := by
      rw [hUMatrix z hz, hGMatrix z hz hzR]
      exact rotationReadout_change_leftFactor (u.map (mid, mid)) (w.map (mid, mid))
        M₀ (M z) A₀ L hM₀ toEndpoint hAnchorMatrix
    refine ⟨hFirst, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    have h := DFunLike.congr_fun hFirst (toPreglue v)
    change stripMap U.matrix (z + (R, 0)) (toEndpoint (toPreglue v)) =
      stripMap G.matrix z (toPreglue v) at h
    rw [hInv'] at h
    exact h.symm
  refine ⟨toEndpoint, toPreglue, rfl, rfl, hInv, hInv', hToEnd, hToPreglue, hMatrices, ?_⟩
  intro z hz hzR
  have hNear : ∀ᶠ q : Point in 𝓝 z, q.1 < -(R / 2) - 1 :=
    (isOpen_lt
      (continuous_fst : Continuous (fun q : Point ↦ q.1))
      (continuous_const : Continuous (fun _ : Point ↦ -(R / 2) - 1))).mem_nhds hzR
  have hForward :
      (fun q : Point ↦ stripMap G.matrix q) =ᶠ[𝓝 z]
        fun q ↦ (stripMap U.matrix (q + (R, 0))).comp toEndpoint := by
    filter_upwards [stripClosed_mem_nhds hz, hNear] with q hq hqr
    exact (hMatrices q hq hqr.le).1.symm
  have hReverse :
      (fun q : Point ↦ stripMap U.matrix (q + (R, 0))) =ᶠ[𝓝 z]
        fun q ↦ (stripMap G.matrix q).comp toPreglue := by
    filter_upwards [stripClosed_mem_nhds hz, hNear] with q hq hqr
    exact (hMatrices q hq hqr.le).2.symm
  exact ⟨hForward, hForward.fderiv_eq, hReverse, hReverse.fderiv_eq⟩

end NegativeCompactFrames

namespace PositiveCompactFrames

variable {output : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}

/-- The literal positive endpoint transport has constant mutually inverse
coordinate alignments with every retained exterior frame.  The uniform
bound is fixed before R.  Neighborhood equalities retain the full
derivatives on the strict exterior region. -/
theorem exists_prescribedTransport_neckAlignment
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u) :
    let U := (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame
    ∃ B : ℝ, 0 < B ∧ ∀ R (hR : T.start ≤ R),
      let G := (T.spliced.field R (T.spliced_le R hR)).ambientFrame
      let anchor : Point := (R, (mid : ℝ))
      ∃ toEndpoint toPreglue : (D → R²) →L[ℝ] (D → R²),
        toEndpoint =
          (cobordismFixedBoundary_smoothLeftInverse (U.matrix (mid, mid))).comp
            (stripMap G.matrix anchor) ∧
        toPreglue =
          (cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix anchor)).comp
            (U.matrix (mid, mid)) ∧
        (∀ v, toPreglue (toEndpoint v) = v) ∧
        (∀ v, toEndpoint (toPreglue v) = v) ∧
        ‖toEndpoint‖ ≤ B ∧ ‖toPreglue‖ ≤ B ∧
        (∀ z ∈ Floer.closedStrip, R / 2 + 1 ≤ z.1 →
          (stripMap U.matrix (z + (-R, 0))).comp toEndpoint = stripMap G.matrix z ∧
          (stripMap G.matrix z).comp toPreglue = stripMap U.matrix (z + (-R, 0))) ∧
        (∀ z ∈ Floer.openStrip, R / 2 + 1 < z.1 →
          ((fun q : Point ↦ stripMap G.matrix q) =ᶠ[𝓝 z]
            fun q ↦ (stripMap U.matrix (q + (-R, 0))).comp toEndpoint) ∧
          fderiv ℝ (fun q : Point ↦ stripMap G.matrix q) z =
            fderiv ℝ (fun q : Point ↦
              (stripMap U.matrix (q + (-R, 0))).comp toEndpoint) z ∧
          ((fun q : Point ↦ stripMap U.matrix (q + (-R, 0))) =ᶠ[𝓝 z]
            fun q ↦ (stripMap G.matrix q).comp toPreglue) ∧
          fderiv ℝ (fun q : Point ↦ stripMap U.matrix (q + (-R, 0))) z =
            fderiv ℝ (fun q : Point ↦ (stripMap G.matrix q).comp toPreglue) z) := by
  let RF := T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu
  let U := RF.ambientFrame
  obtain ⟨BU, hBU, hUBounds⟩ := exists_rotationReadout_normBounds (u.map (mid, mid))
  obtain ⟨BW, hBW, hWBounds⟩ := exists_rotationReadout_normBounds (w.map (mid, mid))
  refine ⟨BU * BW, mul_pos hBU hBW, ?_⟩
  intro R hR
  let RG := T.spliced.field R (T.spliced_le R hR)
  let G := RG.ambientFrame
  let anchor : Point := (R, (mid : ℝ))
  let qAnchor : Square := (stripParameter anchor.1, chordParameter anchor.2)
  let toEndpoint := (cobordismFixedBoundary_smoothLeftInverse (U.matrix (mid, mid))).comp
    (G.matrix qAnchor)
  let toPreglue := (cobordismFixedBoundary_smoothLeftInverse (G.matrix qAnchor)).comp
    (U.matrix (mid, mid))
  have hMid : chordParameter (mid : ℝ) = mid :=
    projIcc_of_mem zero_le_one (mid : ChordInterval).property
  have hAnchorClosed : anchor ∈ Floer.closedStrip := by
    change (mid : ℝ) ∈ Icc (0 : ℝ) 1
    exact (mid : ChordInterval).property
  have hR4 : 4 ≤ R := T.preglue_at.four_le.trans hR
  have hAnchorRegion : R / 2 + 1 ≤ anchor.1 := by
    dsimp only [anchor]
    linarith
  have hPoint : positiveBreakingPreglue coordinates w u R qAnchor = u.map (mid, mid) := by
    have h := (T.preglue_at.at_length R hR).beyond anchor hAnchorClosed hAnchorRegion
    simpa only [stripMap, qAnchor, anchor, Prod.fst_sub, Prod.snd_sub,
      sub_self, sub_zero, stripParameter_zero, hMid] using h
  obtain ⟨hEndAnchor, hPreglueAnchor, hInv, hInv'⟩ :=
    ambientAnchor_changes U G (mid, mid) qAnchor hPoint.symm
  have hU (v : D → R²) :
      ‖U.matrix (mid, mid) v‖ ≤ BU * ‖v‖ ∧
        ‖v‖ ≤ BU * ‖U.matrix (mid, mid) v‖ := by
    have h := hUBounds (RF.matrixMap (mid, mid))
      (fun d ↦ RF.orthogonal d (mid, mid)) v
    simpa only [U, RotationField.ambientFrame_matrix, ← RotationField.readMap_apply] using h
  have hG (v : D → R²) :
      ‖G.matrix qAnchor v‖ ≤ BW * ‖v‖ ∧
        ‖v‖ ≤ BW * ‖G.matrix qAnchor v‖ := by
    have h := hWBounds (RG.matrixMap qAnchor) (fun d ↦ RG.orthogonal d qAnchor) v
    simpa only [G, RG, RotationField.ambientFrame_matrix,
      T.preglue_mid R hR, ← RotationField.readMap_apply] using h
  have hToEnd : ‖toEndpoint‖ ≤ BU * BW := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBU.le hBW.le)
    intro v
    calc
      ‖toEndpoint v‖ ≤ BU * ‖U.matrix (mid, mid) (toEndpoint v)‖ :=
        (hU (toEndpoint v)).2
      _ = BU * ‖G.matrix qAnchor v‖ := by rw [hEndAnchor]
      _ ≤ BU * (BW * ‖v‖) := mul_le_mul_of_nonneg_left (hG v).1 hBU.le
      _ = (BU * BW) * ‖v‖ := by ring
  have hToPreglue : ‖toPreglue‖ ≤ BU * BW := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBU.le hBW.le)
    intro v
    calc
      ‖toPreglue v‖ ≤ BW * ‖G.matrix qAnchor (toPreglue v)‖ :=
        (hG (toPreglue v)).2
      _ = BW * ‖U.matrix (mid, mid) v‖ := by rw [hPreglueAnchor]
      _ ≤ BW * (BU * ‖v‖) := mul_le_mul_of_nonneg_left (hU v).1 hBW.le
      _ = (BU * BW) * ‖v‖ := by ring
  let A₀ : D → M₃ := fun d ↦ (T.flow.rot d (mid : ℝ))ᵀ
  let L : D → M₃ := T.spliced.rightAlign R (T.spliced_le R hR)
  let M (z : Point) (d : D) : M₃ :=
    T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix (z + (-R, 0))
  let M₀ := M anchor
  have hM₀ (d : D) : M₀ d ∈ SO₃ :=
    Submonoid.mul_mem _ (T.flow.mem d anchor.2)
      (by
        simpa only [stripMap] using
          ((T.spliced.Tu d).orthogonal
            (stripParameter (anchor + (-R, 0)).1, chordParameter (anchor + (-R, 0)).2)))
  have hUMatrix (z : Point) (hz : z ∈ Floer.closedStrip) :
      stripMap U.matrix (z + (-R, 0)) =
        RotationField.readMap (u.map (mid, mid)) (fun d ↦ M z d * A₀ d) := by
    have hz' : z + (-R, (0 : ℝ)) ∈ Floer.closedStrip := by
      change z.2 + 0 ∈ Icc (0 : ℝ) 1
      change z.2 ∈ Icc (0 : ℝ) 1 at hz
      simpa only [add_zero] using hz
    have h := prescribedPhysicalFrame_matrix_strip T.flow u.map T.spliced.Tu hz'
    change stripMap U.matrix (z + (-R, 0)) =
      RotationField.readMap (u.map (mid, mid)) (fun d ↦
        T.flow.rot d (z.2 + 0) * stripMap (T.spliced.Tu d).matrix (z + (-R, 0)) *
          (T.flow.rot d (mid : ℝ))ᵀ) at h
    simpa only [add_zero] using h
  have hGMatrix (z : Point) (hz : z ∈ Floer.closedStrip) (hzR : R / 2 + 1 ≤ z.1) :
      stripMap G.matrix z =
        RotationField.readMap (w.map (mid, mid)) (fun d ↦ M z d * L d) := by
    change G.matrix (stripParameter z.1, chordParameter z.2) = _
    rw [RotationField.ambientFrame_matrix, T.preglue_mid R hR, ← RotationField.readMap_apply]
    congr 1
    funext d
    simpa only [RG, RotationField.matrixMap, ContinuousMap.coe_mk, M, L, stripMap,
      Prod.fst_add, Prod.snd_add, add_zero, sub_eq_add_neg] using
      T.frame_beyond R hR d z hz hzR
  have hUAnchor :
      U.matrix (mid, mid) =
        RotationField.readMap (u.map (mid, mid)) (fun d ↦ M₀ d * A₀ d) := by
    simpa only [stripMap, anchor, Prod.fst_add, Prod.snd_add, add_neg_cancel,
      add_zero, stripParameter_zero, hMid] using hUMatrix anchor hAnchorClosed
  have hGAnchor :
      G.matrix qAnchor =
        RotationField.readMap (w.map (mid, mid)) (fun d ↦ M₀ d * L d) :=
    hGMatrix anchor hAnchorClosed hAnchorRegion
  have hAnchorMatrix :
      (RotationField.readMap (u.map (mid, mid)) (fun d ↦ M₀ d * A₀ d)).comp toEndpoint =
        RotationField.readMap (w.map (mid, mid)) (fun d ↦ M₀ d * L d) := by
    rw [← hUAnchor, ← hGAnchor]
    exact ContinuousLinearMap.ext hEndAnchor
  have hMatrices (z : Point) (hz : z ∈ Floer.closedStrip) (hzR : R / 2 + 1 ≤ z.1) :
      (stripMap U.matrix (z + (-R, 0))).comp toEndpoint = stripMap G.matrix z ∧
        (stripMap G.matrix z).comp toPreglue = stripMap U.matrix (z + (-R, 0)) := by
    have hFirst :
        (stripMap U.matrix (z + (-R, 0))).comp toEndpoint = stripMap G.matrix z := by
      rw [hUMatrix z hz, hGMatrix z hz hzR]
      exact rotationReadout_change_leftFactor (u.map (mid, mid)) (w.map (mid, mid))
        M₀ (M z) A₀ L hM₀ toEndpoint hAnchorMatrix
    refine ⟨hFirst, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    have h := DFunLike.congr_fun hFirst (toPreglue v)
    change stripMap U.matrix (z + (-R, 0)) (toEndpoint (toPreglue v)) =
      stripMap G.matrix z (toPreglue v) at h
    rw [hInv'] at h
    exact h.symm
  refine ⟨toEndpoint, toPreglue, rfl, rfl, hInv, hInv', hToEnd, hToPreglue, hMatrices, ?_⟩
  intro z hz hzR
  have hNear : ∀ᶠ q : Point in 𝓝 z, R / 2 + 1 < q.1 :=
    (isOpen_lt
      (continuous_const : Continuous (fun _ : Point ↦ R / 2 + 1))
      (continuous_fst : Continuous (fun q : Point ↦ q.1))).mem_nhds hzR
  have hForward :
      (fun q : Point ↦ stripMap G.matrix q) =ᶠ[𝓝 z]
        fun q ↦ (stripMap U.matrix (q + (-R, 0))).comp toEndpoint := by
    filter_upwards [stripClosed_mem_nhds hz, hNear] with q hq hqr
    exact (hMatrices q hq hqr.le).1.symm
  have hReverse :
      (fun q : Point ↦ stripMap U.matrix (q + (-R, 0))) =ᶠ[𝓝 z]
        fun q ↦ (stripMap G.matrix q).comp toPreglue := by
    filter_upwards [stripClosed_mem_nhds hz, hNear] with q hq hqr
    exact (hMatrices q hq hqr.le).2.symm
  exact ⟨hForward, hForward.fderiv_eq, hReverse, hReverse.fderiv_eq⟩

end PositiveCompactFrames

end Breaking

end JainFirst.Unconditional.ContinuationBreakingFrames
