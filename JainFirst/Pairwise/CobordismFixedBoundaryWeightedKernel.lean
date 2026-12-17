module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSection
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Analysis.SpatialChartTranslationKernel
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartHamiltonianDifferential

/-!
# The true completed translation kernel of the actual zero-H section

The same ambient coefficients used by the actual nonlinear section
annihilate the true physical longitudinal field. With quantitative
decay sufficient for the weighted completion, the nonzero completed
physical jet is therefore a kernel vector of the computed derivative.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative spatialAmbientStructure_apply_inclusion
  contDiffOn_spatialAmbientStructure)
open JainFirst.Analysis
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9200000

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

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

/-- The literal fixed global coefficients in the computed Sobolev
derivative satisfy the true pointwise kernel equation. -/
theorem cobordismFixedBoundary_globalCoefficient_translation_eq_zero
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    {z : Point} (hz : z ∈ openStrip) :
    let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
    fderivWithin ℝ ξ closedStrip z ds +
      C.principal (C.background z, 0) (fderivWithin ℝ ξ closedStrip z dt) +
      fderiv ℝ (fun q : E ↦ C.zerothResidual (C.background z, q)) 0 (ξ z) = 0 := by
  let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
  let Λ := T.smoothReadout
  let Q (z : Point) : Square := (stripParameter z.1, chordParameter z.2)
  let χ := cobordismFixedBoundary_physicalFeatures i u.map F.matrix
  let Φ (p : Point × E) := Λ (χ p.1, p.2)
  let R (p : Point × E) := cobordismFixedBoundary_globalReadout Λ (χ p.1, p.2)
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hw (w : Point) (hw : w ∈ openStrip) : closedStrip ∈ 𝓝 w :=
    mem_of_superset (hopen.mem_nhds hw) (fun _ hx ↦ Ioo_subset_Icc_self hx)
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hχAt (w : Point) (hw₀ : w ∈ openStrip) : ContDiffAt ℝ ∞ χ w :=
    (hχ w (Ioo_subset_Icc_self hw₀)).contDiffAt (hw w hw₀)
  have hΦ (w : Point) (hw₀ : w ∈ openStrip) (v : E) : ContDiffAt ℝ ∞ Φ (w, v) := by
    have hχ' : ContDiffAt ℝ ∞ (χ ∘ (Prod.fst : Point × E → Point)) (w, v) :=
      (hχAt w hw₀).comp (w, v) contDiffAt_fst
    exact T.readout_smooth.contDiffAt.comp (w, v) (hχ'.prodMk contDiffAt_snd)
  have hVert (w : Point) (hw₀ : w ∈ openStrip) (v : E) :
      chartFibreFDeriv Φ w v = fiberDerivative Λ (χ w, v) := by
    change fderiv ℝ (fun a : E ↦ Λ (χ w, a)) v = fiberDerivative Λ (χ w, v)
    exact (hasFDerivAt_fiberDerivative Λ (p := (χ w, v))
      (T.readout_smooth.differentiable (by simp) (χ w, v))).fderiv
  have hBg (w : Point) (hw₀ : w ∈ openStrip) (v : E) (a : Point) :
      chartBaseFDeriv Φ w v a = cobordismFixedBoundary_horizontal Λ (C.background w, v) a := by
    have hu := (hχAt w hw₀).differentiableAt (by simp)
    have h := (T.readout_smooth.differentiable (by simp) (χ w, v)).hasFDerivAt.comp w
      (hu.hasFDerivAt.prodMk (hasFDerivAt_const v w))
    rw [C.background_exact _ (Ioo_subset_Icc_self hw₀)]
    change fderiv ℝ (fun y : Point ↦ Λ (χ y, v)) w a =
      fderiv ℝ Λ (χ w, v) (fderivWithin ℝ χ closedStrip w a, 0)
    rw [fderivWithin_of_mem_nhds (hw w hw₀)]
    exact DFunLike.congr_fun h.fderiv a
  have hcenter (w : Point) : Φ (w, 0) = i (stripMap u.map w) := by
    have hh := (T.exact_readout (Q w) 0 (mem_ball_self T.radius_pos)).symm
    rw [T.center_eq] at hh
    exact hh
  have hNative (w : Point) (hw₀ : w ∈ openStrip) (a : Point) :
      chartBaseFDeriv Φ w 0 a =
        mfderiv I 𝓘(ℝ, W) i (stripMap u.map w) (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w a) := by
    have hs := ((u.smooth w (Ioo_subset_Icc_self hw₀)).contMDiffAt (hw w hw₀)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply w (i.contMDiff.mdifferentiableAt (by simp)) hs a
    rw [mfderiv_eq_fderiv] at h
    change fderiv ℝ (fun y : Point ↦ Φ (y, 0)) w a = _
    rw [funext hcenter]
    exact h
  have hDom : (χ z, (0 : E)) ∈ cobordismFixedBoundary_readoutDomain Λ :=
    T.readout_deriv_injective (Q z) 0 (mem_ball_self T.radius_pos)
  have hRAt : ContDiffAt ℝ ∞ (cobordismFixedBoundary_globalReadout Λ) (χ z, 0) :=
    ((contDiffOn_cobordismFixedBoundary_globalReadout T.readout_smooth) _ hDom).contDiffAt
      ((isOpen_cobordismFixedBoundary_readoutDomain T.readout_smooth).mem_nhds hDom)
  have hR : DifferentiableAt ℝ (fun q ↦ R (z, q)) 0 :=
    (hRAt.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hInv : LeftInverse (R (z, 0)) (chartFibreFDeriv Φ z 0) := by
    rw [hVert z hz]
    exact cobordismFixedBoundary_globalReadout_left hDom
  have hJ0 : DifferentiableAt ℝ C.J (z.2, Φ (z, 0)) := by
    have hMem : (z.2, Φ (z, 0)) ∈ (univ : Set ℝ) ×ˢ C.O :=
      ⟨mem_univ _, by rw [hcenter]; exact C.ambientInclusion (mem_range_self _)⟩
    exact ((contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure C.O_open i.contMDiff
      C.normalize_smooth _ hMem).contDiffAt ((isOpen_univ.prod C.O_open).mem_nhds hMem)).differentiableAt (by simp)
  have hξ : DifferentiableAt ℝ ξ z :=
    (((contDiffOn_cobordismFixedBoundary_longitudinalField i u.map F u.smooth) z
      (Ioo_subset_Icc_self hz)).contDiffAt (hw z hz)).differentiableAt (by simp)
  have hVel : ∀ᶠ w in 𝓝 z, chartFibreFDeriv Φ w 0 (ξ w) = chartBaseFDeriv Φ w 0 ds := by
    filter_upwards [hopen.mem_nhds hz] with w hw₀
    rw [hVert w hw₀, hNative w hw₀]
    change fiberDerivative Λ (cobordismFixedBoundaryFeature i u.map F.matrix (Q w), 0)
      (cobordismFixedBoundary_longitudinalField u.map F.frame w) = _
    rw [T.center_deriv, F.matrix_eq,
      cobordismFixedBoundary_longitudinalField_eq_open u.map F.frame hw₀, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hPDE : ∀ᶠ w in 𝓝 z, spatialChartPerturbedCRResidual Φ (fun y v ↦ C.J (y.2, v))
      (fun _ _ ↦ 0) ds dt w 0 = 0 := by
    filter_upwards [hopen.mem_nhds hz] with w hw₀
    have hEq := u.equation w hw₀
    rw [stripTimeDerivative, show (fun v ↦ A.hamiltonian (w.2, v)) = fun _ ↦ 0 from funext (hZero w.2),
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hEq
    change chartBaseFDeriv Φ w 0 ds + C.J (w.2, Φ (w, 0)) (chartBaseFDeriv Φ w 0 dt - 0) = 0
    rw [sub_zero, hNative w hw₀ ds, hNative w hw₀ dt, hcenter w]
    have hJ := spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure C.O_open i.contMDiff
      C.normalize_smooth (fun x _ ↦ C.ambientInclusion (mem_range_self x)) C.normalize_left w.2 (stripMap u.map w)
      (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w dt)
    unfold CobordismFixedBoundarySpatialSectionData.J
    rw [hJ]
    let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i (stripMap u.map w)
    let a : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w ds
    let b : E := A.complexStructure.tangentEndomorphism (w.2, stripMap u.map w)
      (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w dt)
    have he : a + b = 0 := hEq
    change D a + D b = 0
    rw [← map_add, he, map_zero]
  have hLin := spatialChartPerturbedCR_translation_eq_zero ((hΦ z hz 0).of_le (by simp)) hJ0
    (differentiableAt_const _) hR hξ hInv hVel hPDE
  have ht (v : E) : cobordismFixedBoundary_timedValue Λ (C.background z, v) = (z.2, Φ (z, v)) := by
    rw [C.background_exact _ (Ioo_subset_Icc_self hz)]
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz))) rfl
  have hPr : C.principal (C.background z, 0) = (R (z, 0)).comp
      ((C.J (z.2, Φ (z, 0))).comp (chartFibreFDeriv Φ z 0)) := by
    rw [C.principal_eq]
    change cobordismFixedBoundary_principal Λ C.J (C.background z, 0) = _
    unfold cobordismFixedBoundary_principal
    rw [ht, hVert z hz, C.background_exact _ (Ioo_subset_Icc_self hz)]
    rfl
  have hF : (fun q : E ↦ C.zerothResidual (C.background z, q)) =
      fun q ↦ R (z, q) (spatialChartPerturbedCRResidual Φ (fun y v ↦ C.J (y.2, v))
        (fun _ _ ↦ 0) ds dt z q) := by
    funext q
    rw [C.zerothResidual_eq]
    change cobordismFixedBoundary_zerothResidual Λ C.J (C.background z, q) = _
    unfold cobordismFixedBoundary_zerothResidual
    change _ = R (z, q) (chartBaseFDeriv Φ z q ds +
      C.J (z.2, Φ (z, q)) (chartBaseFDeriv Φ z q dt - 0))
    rw [sub_zero, ht, hBg z hz q ds, hBg z hz q dt, C.background_exact _ (Ioo_subset_Icc_self hz)]
    rfl
  change fderivWithin ℝ ξ closedStrip z ds + C.principal (C.background z, 0)
    (fderivWithin ℝ ξ closedStrip z dt) +
    fderiv ℝ (fun q : E ↦ C.zerothResidual (C.background z, q)) 0 (ξ z) = 0
  rw [hPr, hF, fderivWithin_of_mem_nhds (hw z hz)]
  exact hLin

/-- At the actual zero-H strip, the nonzero weighted translation jet is
in the kernel of the derivative of the native nonlinear section. -/
theorem exists_cobordismFixedBoundary_actualWeightedTranslationKernel
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hn : u.Nonstationary)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
    (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁))
    {rate R B : ℝ} (hRate : δ < rate)
    (hDec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z dt)‖ ≤
        B * Real.exp (-(rate * |z.1|))) :
    let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
    ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → E × E × E) =ᵐ[volume.restrict openStrip]
        stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)) ∧ orbit ≠ 0 ∧ slice orbit = 1 ∧
        C.linearization orbit = 0 := by
  let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
  let w (z : Point) := (F.frame (stripParameter z.1, chordParameter z.2)).symm
    (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)
  obtain ⟨orbit, slice, hRaw, hnonzero, hSlice⟩ := exists_cobordismFixedBoundary_weightedTranslation_of_decay
    i j₀ j₁ u hn h₀ h₁ F hRate hDec
  refine ⟨orbit, slice, hRaw, hnonzero, hSlice, ?_⟩
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hRawξ : (orbit.val : Point → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ := by
    filter_upwards [hRaw, ae_restrict_mem hopen.measurableSet] with z hz hs
    have he : w =ᶠ[𝓝 z] ξ := by
      filter_upwards [hopen.mem_nhds hs] with q hq
      exact (cobordismFixedBoundary_longitudinalField_eq_open u.map F.frame hq).symm
    rw [hz]
    change stripJet δ w z = stripJet δ ξ z
    rw [stripJet, stripJet, he.self_of_nhds, he.fderivWithin_eq_of_nhds]
  apply Lp.ext
  have hLin := C.S.spatialLinearization_ae C.background C.U C.U_open C.principal C.zerothResidual
    C.principal_smooth C.zerothResidual_smooth C.background_mem orbit
  filter_upwards [hLin, hRawξ, ae_restrict_mem hopen.measurableSet,
    Lp.coeFn_zero E 4 (volume.restrict openStrip)] with z hz hj hs hzero
  change C.S.spatialLinearization C.background C.U C.U_open C.principal C.zerothResidual
    C.principal_smooth C.zerothResidual_smooth orbit z = _
  rw [hz, hj, hzero]
  let ρ := Real.exp (δ * |z.1|)
  change ρ • fderivWithin ℝ ξ closedStrip z ds +
    C.principal (C.background z, 0) (ρ • fderivWithin ℝ ξ closedStrip z dt) +
    fderiv ℝ (fun q : E ↦ C.zerothResidual (C.background z, q)) 0 (ρ • ξ z) = 0
  have hK := cobordismFixedBoundary_globalCoefficient_translation_eq_zero u hZero F C hs
  rw [map_smul, map_smul, ← smul_add, ← smul_add, hK, smul_zero]

end JainFirst.Pairwise
