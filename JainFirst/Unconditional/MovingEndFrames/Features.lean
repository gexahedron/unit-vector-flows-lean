module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Domain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! One longitudinal clock and first jet bound before the length of the breaking neck is chosen. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance movingEndFeaturesLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance movingEndFeaturesFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndFeaturesProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)


def endFeatures (ℓ : C(Square,ℝ)) (v : C(Square,Target))
    (Fr : CobordismFixedBoundaryAmbientFrame incl v) : C(Square,Feature) :=
  ℓ.prodMk (cobordismFixedBoundaryFeature incl v Fr.matrix)

theorem end_features (T₀ Bv Bf : ℝ) :
    ∃ (ℓ : C(Square,ℝ)) (L : ℝ), 0 ≤ L ∧
      ∀ (v : C(Square,Target)) (Fr : CobordismFixedBoundaryAmbientFrame incl v),
      ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v) S₀ →
      (∀ z ∈ S₀, ‖fderivWithin ℝ (fun w : Point ↦ incl (stripMap v w)) S₀ z‖ ≤ Bv) →
      (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap Fr.matrix) S₀ z‖ ≤ Bf) →
      ContDiffOn ℝ ∞ (stripMap (endFeatures ℓ v Fr)) S₀ ∧
      (∀ z ∈ S₀, endClock (stripMap (endFeatures ℓ v Fr) z) =
        (continuationBoundedLength (|T₀|+2) z.1,z.2)) ∧
      ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap (endFeatures ℓ v Fr)) S₀ z‖ ≤ L := by
  obtain ⟨l, hl, _, _⟩ :=
    exists_continuationBoundedLength_compactification (R := |T₀| + 2) (by positivity)
  let ℓ : C(Square, ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  obtain ⟨BL,hBL,hL⟩ := exists_continuationBoundedLength_firstJetBound_at (|T₀| + 2) (by positivity)
  refine ⟨ℓ,max BL (max 1 (max Bv Bf)),hBL.trans (le_max_left _ _),?_⟩
  intro v Fr hv hvd hFd
  let tC : C(Square, ℝ) := ⟨fun p ↦ (p.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let vA : C(Square, Ambient) := ⟨fun p ↦ incl (v p), (incl).contMDiff.continuous.comp v.continuous⟩
  have tSmooth : ContDiffOn ℝ ∞ (stripMap tC) S₀ :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hℓeq : stripMap ℓ = fun z : Point ↦ continuationBoundedLength (|T₀| + 2) z.1 :=
    funext fun z ↦ hl z.1
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) S₀ := by
    rw [hℓeq]
    exact ((contDiff_continuationBoundedLength _).comp contDiff_fst).contDiffOn
  have vASmooth : ContDiffOn ℝ ∞ (stripMap vA) S₀ := ((incl).contMDiff.comp_contMDiffOn hv).contDiffOn
  have htB (z : Point) (hz : z ∈ S₀) : ‖fderivWithin ℝ (stripMap tC) S₀ z‖ ≤ 1 := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap tC) L S₀ z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz)]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  refine ⟨ℓSmooth.prodMk (contDiffOn_cobordismFixedBoundary_physicalFeatures incl v Fr hv),
    fun z hz ↦ Prod.ext (hl z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz)),?_⟩
  intro z hz
  have hℓB : ‖fderivWithin ℝ (stripMap ℓ) S₀ z‖ ≤ BL := by rw [hℓeq]; exact hL z hz
  have h2 := norm_fderivWithin_stripMap_prodMk_le vA Fr.matrix vASmooth Fr.matrix_smooth hz
    (hvd z hz) (hFd z hz)
  have h3 := norm_fderivWithin_stripMap_prodMk_le tC (vA.prodMk Fr.matrix) tSmooth
    (vASmooth.prodMk Fr.matrix_smooth) hz (htB z hz) h2
  exact norm_fderivWithin_stripMap_prodMk_le ℓ (tC.prodMk (vA.prodMk Fr.matrix))
    ℓSmooth (tSmooth.prodMk (vASmooth.prodMk Fr.matrix_smooth)) hz hℓB h3

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
