module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteResidual
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.NativeInterface.V2.Strips

/-!
# Off-centre physical residual in the same fixed-boundary tube

On a smooth displacement, the exact finite-family coefficients and its
two derivative slots are the original physical Cauchy--Riemann residual
under the true vertical frame at the displaced map, not the centre frame.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance finiteStateReadoutFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance finiteStateReadoutFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteStateReadoutFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteStateReadoutJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance finiteStateReadoutJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  {n : ℕ} (B : (Fin n → ℝ) → StripData form)

/-- At the reference parameter the entire original principal coefficient,
including all displacements, is unchanged. -/
theorem supportedFinitePrincipal_reference
    (hRef : ∀ q : ℝ × M, (B 0).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (p : Jets × E) : C.supportedFinitePrincipal B (0,p) = C.principal p := by
  rw [supportedFinitePrincipal, C.principal_eq]
  unfold cobordismFixedBoundary_principal spatialAmbientStructure
  rw [hRef]

/-- At every small physical tube value the coefficient's time and target
are the original time and the actual ambient inclusion of that value. -/
theorem finiteState_timedValue (z : Point) (hz : z ∈ closedStrip)
    (v : E) (hv : v ∈ ball 0 T.radius) :
    cobordismFixedBoundary_timedValue T.smoothReadout (C.background z,v) =
      (z.2, i (T.tube ((stripParameter z.1, chordParameter z.2),v))) := by
  rw [C.background_exact z hz]
  exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    (T.exact_readout (stripParameter z.1, chordParameter z.2) v hv).symm

/-- Agreement of the native deformed and reference structures at a physical
tube point freezes both entire nonlinear coefficient slots there. -/
theorem supportedFiniteCoefficients_frozenAt (a : (Fin n → ℝ)) (z : Point) (hz : z ∈ closedStrip)
    (v : E) (hv : v ∈ ball 0 T.radius)
    (hJ : (B a).complexStructure.tangentEndomorphism (z.2,T.tube ((stripParameter z.1, chordParameter z.2),v)) =
      (B 0).complexStructure.tangentEndomorphism (z.2,T.tube ((stripParameter z.1, chordParameter z.2),v))) :
    C.supportedFinitePrincipal B (a,C.background z,v) = C.supportedFinitePrincipal B (0,C.background z,v) ∧
    C.supportedFiniteZerothResidual B (a,C.background z,v) = C.supportedFiniteZerothResidual B (0,C.background z,v) := by
  let x := T.tube ((stripParameter z.1, chordParameter z.2),v)
  have he : spatialAmbientStructure i C.normalize (B a).complexStructure (z.2, i x) =
      spatialAmbientStructure i C.normalize (B 0).complexStructure (z.2, i x) := by
    unfold spatialAmbientStructure
    change (mfderiv I 𝓘(ℝ, W) i (C.normalize (i x))).comp
        (((B a).complexStructure.tangentEndomorphism (z.2, C.normalize (i x))).comp
          (mfderiv 𝓘(ℝ, W) I C.normalize (i x))) = _
    rw [C.normalize_left x, hJ]
  have h := (C.finiteState_timedValue z hz v hv)
  constructor
  · unfold supportedFinitePrincipal cobordismFixedBoundary_principal
    rw [h, he]
  · unfold supportedFiniteZerothResidual cobordismFixedBoundary_zerothResidual
    rw [h, he]

section Physical

variable (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip)
  (a : (Fin n → ℝ)) (hZero : ∀ t x, (B a).hamiltonian (t, x) = 0)
  (ξ : Point → E) (b : StripW1p δ planes 4) (hb : b ∈ C.S.region)
  (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
  (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
  (hMargin : ∀ z ∈ closedStrip, ξ z ∈ ball 0 T.radius)

include hu hZero hb hξ hjet hMargin in
/-- The two genuine derivative slots and the unfactored coefficient term
are exactly the displaced strip equation under its own vertical inverse. -/
theorem supportedFiniteStateResidual_eq_physical {z : Point} (hz : z ∈ openStrip) :
    fderivWithin ℝ ξ closedStrip z ds +
      C.supportedFinitePrincipal B (a,C.background z,ξ z) (fderivWithin ℝ ξ closedStrip z dt) +
      C.supportedFiniteZerothResidual B (a,C.background z,ξ z) =
    (C.S.frame b z) (stripResidual (B a) (C.S.map b) z) := by
  let q (w : Point) : Square := (stripParameter w.1, chordParameter w.2)
  let χ := cobordismFixedBoundary_physicalFeatures i u₀ F.matrix
  let Λ := T.smoothReadout
  let ψ := stripMap (C.S.map b)
  let p : Jets × E := (C.background z, ξ z)
  let V := fiberDerivative Λ (χ z, ξ z)
  let L := cobordismFixedBoundary_globalReadout Λ (χ z, ξ z)
  let e : E ≃L[ℝ] E := C.S.frame b z
  let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i (ψ z)
  let A₀ : E →L[ℝ] E := (B a).complexStructure.tangentEndomorphism (z.2,ψ z)
  let J := spatialAmbientStructure i C.normalize (B a).complexStructure (z.2,i (ψ z))
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hzN : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hValue (w : Point) (hw : w ∈ closedStrip) : C.S.value b ⟨w,hw⟩ = ξ w :=
    C.S.value_smooth ξ b hξ hjet ⟨w,hw⟩
  have hTubeFun (w : Point) (v : E) : C.S.tube (w,v) = T.tube (q w,v) := by
    rw [← C.S.compactTube_pullback, C.compactTube_eq]
  have hMap (w : Point) (hw : w ∈ closedStrip) : ψ w = T.tube (q w,ξ w) := by
    change stripMap (C.S.map b) w = _
    rw [C.S.stripMap_eq_tube hb hw, hValue w hw, hTubeFun]
  have hReadMap : (fun w : Point ↦ Λ (χ w,ξ w)) =ᶠ[𝓝 z] i ∘ ψ := by
    filter_upwards [hzN] with w hw
    exact (T.exact_readout (q w) (ξ w) (hMargin w hw)).symm.trans (congrArg i (hMap w hw).symm)
  have hψ : ContMDiffOn 𝓘(ℝ, Point) I ∞ ψ closedStrip := by
    refine (C.S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hξ).contMDiffOn)
      (fun w hw ↦ ⟨hw, (show ξ w ∈ ball (0 : E) C.S.radius from
        hValue w hw ▸ C.S.value_ball hb ⟨w,hw⟩)⟩)).congr ?_
    intro w hw
    change ψ w = C.S.tube (w,ξ w)
    rw [hMap w hw, hTubeFun]
  have hDiffψ := ((hψ z hzC).contMDiffAt hzN).mdifferentiableAt (by simp)
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu
  have hχd := ((hχ z hzC).contDiffAt hzN).differentiableAt (by simp)
  have hξd := ((hξ z hzC).contDiffAt hzN).differentiableAt (by simp)
  have hΛd := (T.readout_smooth.differentiable (by simp) (χ z,ξ z)).hasFDerivAt.comp z
    (hχd.hasFDerivAt.prodMk hξd.hasFDerivAt)
  have hPoint : cobordismFixedBoundary_valueFeature p = (χ z,ξ z) := by
    change cobordismFixedBoundary_valueFeature (C.background z,ξ z) = _
    rw [C.background_exact z hzC]
    rfl
  have hTime : cobordismFixedBoundary_timedValue Λ p = (z.2,i (ψ z)) :=
    (C.finiteState_timedValue z hzC (ξ z) (hMargin z hzC)).trans
      (congrArg (fun x : M ↦ (z.2, i x)) (hMap z hzC).symm)
  have hHorizontal (w : Point) :
      cobordismFixedBoundary_horizontal Λ p w + V (fderivWithin ℝ ξ closedStrip z w) =
        D (mfderiv 𝓘(ℝ, Point) I ψ z w) := by
    have hphys := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp)) hDiffψ w
    rw [mfderiv_eq_fderiv] at hphys
    have hDer := congrArg (fun A : Point →L[ℝ] W ↦ A w) (hΛd.congr_of_eventuallyEq hReadMap.symm).fderiv
    change fderiv ℝ (i ∘ ψ) z w = fderiv ℝ Λ (χ z,ξ z) (fderiv ℝ χ z w,fderiv ℝ ξ z w) at hDer
    have hH : cobordismFixedBoundary_horizontal Λ p w = fderiv ℝ Λ (χ z,ξ z) (fderiv ℝ χ z w,0) := by
      change cobordismFixedBoundary_horizontal Λ (C.background z,ξ z) w = _
      rw [C.background_exact z hzC]
      change fderiv ℝ Λ (χ z,ξ z) (fderivWithin ℝ χ closedStrip z w,0) = _
      rw [fderivWithin_of_mem_nhds hzN]
    calc
      _ = fderiv ℝ Λ (χ z,ξ z) (fderiv ℝ χ z w,fderiv ℝ ξ z w) := by
        rw [hH, fderivWithin_of_mem_nhds hzN]
        change fderiv ℝ Λ (χ z,ξ z) (fderiv ℝ χ z w,0) +
          fderiv ℝ Λ (χ z,ξ z) (0,fderiv ℝ ξ z w) = _
        rw [← map_add]
        congr 1
        simp
      _ = fderiv ℝ (i ∘ ψ) z w := hDer.symm
      _ = _ := hphys
  have hE (v : E) : e.symm v =
      (mfderiv 𝓘(ℝ, E) I (fun d ↦ T.tube (q z,d)) (ξ z) v : E) := by
    calc
      _ = ((C.S.tube_frame z (C.S.value b ⟨z,hzC⟩) (C.S.value_ball hb ⟨z,hzC⟩)).symm v : E) :=
        congrArg (fun A : E ≃L[ℝ] E ↦ A.symm v) (C.S.frame_eq_tubeFrame hb hzC)
      _ = (mfderiv 𝓘(ℝ, E) I (fun d ↦ C.S.tube (z,d)) (C.S.value b ⟨z,hzC⟩) v : E) :=
        C.S.tube_frame_symm z (C.S.value b ⟨z,hzC⟩) (C.S.value_ball hb ⟨z,hzC⟩) v
      _ = _ := by
        rw [show (fun d : E ↦ C.S.tube (z,d)) = (fun d ↦ T.tube (q z,d)) from funext (hTubeFun z),
          hValue z hzC]
        rfl
  have hVD (v : E) : V v = D (e.symm v) := by
    have h := DFunLike.congr_fun (T.derivative_readout (q z) (ξ z) (hMargin z hzC)) v
    change V v = mfderiv I 𝓘(ℝ, W) i (T.tube (q z,ξ z))
      (mfderiv 𝓘(ℝ, E) I (fun d ↦ T.tube (q z,d)) (ξ z) v) at h
    let di (x : M) : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i x
    change V v = di (T.tube (q z,ξ z)) _ at h
    have hk : V v = D (show E from mfderiv 𝓘(ℝ, E) I (fun d ↦ T.tube (q z,d)) (ξ z) v) :=
      h.trans (congrArg (fun x : M ↦ di x
        (show E from mfderiv 𝓘(ℝ, E) I (fun d ↦ T.tube (q z,d)) (ξ z) v)) (hMap z hzC).symm)
    exact hk.trans (congrArg (fun y : E ↦ D y) (hE v).symm)
  have hLV : LeftInverse L V := cobordismFixedBoundary_globalReadout_left
    (T.readout_deriv_injective (q z) (ξ z) (hMargin z hzC))
  have hLD (v : E) : L (D v) = e v := by
    have h := hVD (e v)
    rw [e.symm_apply_apply] at h
    rw [← h]
    exact hLV (e v)
  have hJ (v : E) : J (D v) = D (A₀ v) :=
    spatialAmbientStructure_apply_inclusion i C.normalize (B a).complexStructure C.O_open i.contMDiff
      C.normalize_smooth (fun x _ ↦ C.ambientInclusion (mem_range_self x)) C.normalize_left z.2 _ v
  have hG (v : E) : C.supportedFinitePrincipal B (a,p) v = L (J (V v)) := by
    unfold supportedFinitePrincipal cobordismFixedBoundary_principal
    rw [hPoint, hTime]
    rfl
  have hZ : C.supportedFiniteZerothResidual B (a,p) =
      L (cobordismFixedBoundary_horizontal Λ p ds + J (cobordismFixedBoundary_horizontal Λ p dt)) := by
    unfold supportedFiniteZerothResidual cobordismFixedBoundary_zerothResidual
    rw [hPoint, hTime]
  have hτ : stripTimeDerivative (B a) (C.S.map b) z = mfderiv 𝓘(ℝ, Point) I ψ z dt := by
    rw [stripTimeDerivative, show (fun x ↦ (B a).hamiltonian (z.2, x)) = fun _ ↦ 0 from
      funext (hZero z.2), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  let ξs := fderivWithin ℝ ξ closedStrip z ds
  let ξt := fderivWithin ℝ ξ closedStrip z dt
  let hs := cobordismFixedBoundary_horizontal Λ p ds
  let ht := cobordismFixedBoundary_horizontal Λ p dt
  let ms : E := mfderiv 𝓘(ℝ, Point) I ψ z ds
  let mt : E := mfderiv 𝓘(ℝ, Point) I ψ z dt
  change ξs + C.supportedFinitePrincipal B (a,p) ξt + C.supportedFiniteZerothResidual B (a,p) =
    e (stripResidual (B a) (C.S.map b) z)
  rw [hG, hZ]
  calc
    ξs + L (J (V ξt)) + L (hs + J ht) =
        L ((hs + V ξs) + J (ht + V ξt)) := by
      simp only [map_add, hLV ξs]
      abel
    _ = L (D ms + D (A₀ mt)) := by
      rw [show hs + V ξs = D ms from hHorizontal ds, show ht + V ξt = D mt from hHorizontal dt, hJ]
    _ = e (ms + A₀ mt) := by rw [← map_add, hLD]
    _ = e (stripResidual (B a) (C.S.map b) z) := by
      rw [stripResidual, hτ]
      rfl

end Physical

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
