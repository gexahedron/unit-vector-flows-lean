module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSection
import all JainFirst.Floer.StripCore

/-!
# Construct an ordinary auxiliary section with a prescribed normalizer

The existing geometric section construction is repeated with its smooth
ambient retraction supplied by the caller. This preserves that retraction
literally while constructing the actual nonlinear section on the supplied
frame and compact tube. No Fredholm, index, regularity or operator comparison
is assumed. The construction is an auxiliary comparison section, not a
replacement for an already selected continuation packet.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.ContinuationIdentityFace

open JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative spatialAmbientStructure spatialAmbientStructure_apply_inclusion
  contDiffOn_spatialAmbientStructure)
open NativeInterface.V2
open JainFirst.Analysis (boundedCompositionDomain)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

private theorem prescribedNormalizer_closed_subset_closure :
    closedStrip ⊆ closure openStrip := by
  have hp : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [openStrip])
  have hc : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [closedStrip])
  rw [hp, hc, closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]

/-- At the actual zero-H strip and its genuine corrected tube, construct
the native nonlinear weighted section, provided the actual first spatial
background is bounded. -/
theorem exists_actualSpatialSection_with_normalizer [I.Boundaryless]
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
    (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    (B : ℝ) (hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u.map F.matrix) closedStrip z‖ ≤ B)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (O : Set W) (hO : IsOpen O) (hiO : range i ⊆ O)
    (ν : W → M) (hν : ContMDiffOn 𝓘(ℝ, W) I ∞ ν O)
    (hid : Function.LeftInverse ν i) :
    ∃ C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁),
      C.normalize = ν ∧ C.O = O := by
  let J := spatialAmbientStructure i ν A.complexStructure
  let Λ := T.smoothReadout
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
  obtain ⟨b, U, r, hb, hU, hr, hR, hBg, hCoeff⟩ :=
    exists_cobordismFixedBoundary_actualSpatialCoefficientDomain F T u.smooth B hB hO hiO
  have hsub : ball (0 : E) r ⊆ ball 0 T.radius := ball_subset_ball hR
  obtain ⟨value, hvalue, _⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  let Q (z : Point) : Square := (stripParameter z.1, chordParameter z.2)
  let S : SpatialStripTube I (M := M) δ planes :=
    { value := value
      value_smooth := hvalue
      radius := r
      radius_pos := hr
      tube := fun p ↦ T.tube (Q p.1, p.2)
      compactTube := T.tube
      compactTube_continuous := T.tube_continuous.mono (prod_mono le_rfl hsub)
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := (T.physical_smooth F.matrix_smooth u.smooth).mono (prod_mono le_rfl hsub)
      tube_injective := fun z ↦ (T.fiber_injective (Q z)).mono hsub
      tube_frame := fun z v hv ↦ (T.fiberFrame (Q z) v (hsub hv)).symm
      tube_frame_symm := by
        intro z v hv a
        simpa only [ContinuousLinearEquiv.symm_symm] using T.fiberFrame_apply (Q z) v (hsub hv) a }
  have hJ' : ContDiffOn ℝ ∞ J (univ ×ˢ O) :=
    contDiffOn_spatialAmbientStructure i ν A.complexStructure hO i.contMDiff hν
  have hCoeffs := contDiffOn_cobordismFixedBoundary_coefficients T.readout_smooth hJ'
  refine ⟨{
    S := S
    compactTube_eq := rfl
    centre := ContinuousMap.ext fun q ↦ (S.map_zero q).trans (T.center_eq q)
    centreFrame := fun w a h0 ↦ by
      simpa only [S, ContinuousLinearEquiv.symm_symm] using T.fiberFrame_atCenter F.frame F.matrix_eq (Q w) (hsub h0) a
    O := O
    O_open := hO
    ambientInclusion := hiO
    normalize := ν
    normalize_smooth := hν
    normalize_left := hid
    background := b
    background_exact := hb
    U := U
    U_open := hU
    background_mem := hBg
    coefficientDomain := hCoeff
    principal := cobordismFixedBoundary_principal Λ J
    zerothResidual := cobordismFixedBoundary_zerothResidual Λ J
    principal_eq := rfl
    zerothResidual_eq := rfl
    principal_smooth := hCoeffs.1.mono hCoeff
    zerothResidual_smooth := hCoeffs.2.mono hCoeff
    baseResidual_zero := ?_
  }, rfl, rfl⟩
  let f₀ : Point → E := fun z ↦ cobordismFixedBoundary_zerothResidual Λ J (b z, 0)
  have hcf := hCoeffs.2.continuousOn
  have hb₀ : ∀ z : Point, (b z, (0 : E)) ∈ cobordismFixedBoundary_coefficientDomain Λ O := fun z ↦
    hCoeff ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self hr⟩
  have hcont : Continuous f₀ := hcf.comp_continuous (b.continuous.prodMk continuous_const) hb₀
  suffices EqOn f₀ (fun _ ↦ 0) openStrip from
    fun z hz ↦ this.closure hcont continuous_const (prescribedNormalizer_closed_subset_closure hz)
  intro z hz
  have hClosed : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hNear : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ hy ↦ Ioo_subset_Icc_self hy)
  let χ := cobordismFixedBoundary_physicalFeatures i u.map F.matrix
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hχd := ((hχ z hClosed).contDiffAt hNear).differentiableAt (by simp)
  have hΛ₀ (w : Point) : Λ (χ w, 0) = i (stripMap u.map w) := by
    have hc := (T.exact_readout (Q w) 0 (mem_ball_self T.radius_pos)).symm
    rw [T.center_eq] at hc
    exact hc
  have hD (v : Point) : cobordismFixedBoundary_horizontal Λ (b z, 0) v =
     mfderiv I 𝓘(ℝ, W) i (stripMap u.map z) (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z v) := by
    have hdiff := (T.readout_smooth.differentiable (by simp) (χ z, 0)).hasFDerivAt.comp z
      (hχd.hasFDerivAt.prodMk (hasFDerivAt_const (0 : E) z))
    have hphys := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
      (((u.smooth z hClosed).contMDiffAt hNear).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at hphys
    have heq : Λ ∘ (fun w : Point ↦ (χ w, (0 : E))) = i ∘ stripMap u.map := funext hΛ₀
    have hcomp : fderiv ℝ (i ∘ stripMap u.map) z =
        (fderiv ℝ Λ (χ z, 0)).comp ((fderiv ℝ χ z).prod 0) := by
      rw [← heq]
      exact hdiff.fderiv
    rw [hb z hClosed, ← hphys, hcomp]
    change fderiv ℝ Λ (χ z, 0) (fderivWithin ℝ χ closedStrip z v, 0) = _
    rw [fderivWithin_of_mem_nhds hNear]
    rfl
  have hJ (v : E) :
      J (z.2, i (stripMap u.map z)) (mfderiv I 𝓘(ℝ, W) i (stripMap u.map z) v) =
        mfderiv I 𝓘(ℝ, W) i (stripMap u.map z)
          (A.complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v) :=
    spatialAmbientStructure_apply_inclusion i ν A.complexStructure hO i.contMDiff hν
      (fun x _ ↦ hiO (mem_range_self x)) hid z.2 (stripMap u.map z) v
  have he : cobordismFixedBoundary_timedValue Λ (b z, 0) = (z.2, i (stripMap u.map z)) := by
    rw [hb z hClosed]
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hClosed)) (hΛ₀ z)
  have hEq := u.equation z hz
  rw [stripTimeDerivative, show (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 from funext (hZero z.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hEq
  change cobordismFixedBoundary_zerothResidual Λ J (b z, 0) = 0
  unfold cobordismFixedBoundary_zerothResidual
  rw [hD ds, hD dt, he, hJ]
  let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i (stripMap u.map z)
  let x : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds
  let y : E := A.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
    (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt)
  have hxy : x + y = 0 := hEq
  change cobordismFixedBoundary_globalReadout Λ (cobordismFixedBoundary_valueFeature (b z, 0))
    (D x + D y) = 0
  rw [← map_add, hxy, map_zero, map_zero]

end JainFirst.Unconditional.ContinuationIdentityFace
