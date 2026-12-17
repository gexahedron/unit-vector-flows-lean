module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualPrincipal
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
public import JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import all JainFirst.Floer.StripCore
import all JainFirst.StripComplexRealization

/-!
# Interior CR tests and continuous intrinsic fields of the actual section

The literal nonlinear weighted section, in its original physical tube, supplies
the operator tests and both continuous tangent/cotangent fields used by the
weighted relative perturbation detector.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.UREG Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

local notation "Point" => (ℝ × ℝ)
local notation "Ω" => openComplexStrip
local notation "ρ" => Complex.equivRealProdCLM
local notation "ν" => Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ)
local notation "dt" => ((0, 1) : Point)
local instance finiteCokernelTestsFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixedBoundaryCokernel_uniqueDiff : UniqueDiffOn ℝ closedStrip := by
  have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    Set.ext (fun z ↦ by simp [closedStrip])
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {form : SmoothTwoForm I M} {A : StripData form}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}

section Tests

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance finiteCokernelTestsFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteCokernelTestsFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteCokernelTestsJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance finiteCokernelTestsJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance finiteCokernelTestsFiniteMatrix : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional
local instance finiteCokernelTestsFiniteDerivative : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance finiteCokernelTestsProperJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance finiteCokernelTestsProperModel : ProperSpace E := FiniteDimensional.proper ℝ E

/-- All classical compact interior tests lift to the exact original weighted
moving-trace domain. The principal is the actual conjugated almost complex
structure, and the same centre residual gives the zero-order coefficient. -/
theorem cobordismFixedBoundary_actualComplexInteriorTests
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) :
    ∃ Jcr Scr : ℂ → E →L[ℝ] E,
      ContDiffOn ℝ ∞ Jcr Ω ∧ ContDiffOn ℝ ∞ Scr Ω ∧
      (∀ z ∈ Ω, Jcr z * Jcr z = -1) ∧
      ∀ φ : 𝓓(Ω, E), ∃ x : StripW1p δ planes 4,
        nativeComplexStripLpEquiv 4 (C.linearization x) =ᵐ[ν] fun z ↦
          Real.exp (δ * |z.re|) •
            (fderiv ℝ (φ : ℂ → E) z 1 + Jcr z (fderiv ℝ (φ : ℂ → E) z Complex.I) + Scr z (φ z)) := by
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hd := hχ.fderivWithin (m := ∞) fixedBoundaryCokernel_uniqueDiff (by simp)
  have hBackground : ContDiffOn ℝ ∞ (fun w : Point ↦ C.background w) openStrip :=
    ((hχ.prodMk hd).congr C.background_exact).mono (fun _ hw ↦ Ioo_subset_Icc_self hw)
  apply C.S.spatialLinearization_interiorTests C.background C.U C.U_open
    C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth C.background_mem hBackground
  intro w hw
  let e := F.frame (stripParameter w.1, chordParameter w.2)
  let J := A.complexStructure.tangentEndomorphism (w.2, stripMap u.map w)
  have he (v : E) : C.principal (C.background w, 0) v = e.symm (J (e v)) :=
    cobordismFixedBoundary_actualPrincipal_eq C w (Ioo_subset_Icc_self hw) v
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
  rw [he x, he (e.symm (J (e x))), e.apply_symm_apply]
  change e.symm (A.complexStructure.tangentEndomorphism (w.2, stripMap u.map w)
    (A.complexStructure.tangentEndomorphism (w.2, stripMap u.map w) (e x))) = -x
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, map_neg, e.symm_apply_apply]

end Tests

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
private theorem continuous_fixedBoundaryAmbientCotangentPair :
    Continuous (fun q : W × (W →L[ℝ] ℝ) ↦ (⟨q.1,q.2⟩ : CotangentBundle 𝓘(ℝ, W) W)) := by
  apply continuous_iff_continuousAt.2
  intro q
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst,?_⟩
  have hInv (x : W) :
      (trivializationAt W (TangentSpace 𝓘(ℝ, W)) q.1).symmL ℝ x = ContinuousLinearMap.id ℝ W :=
    (TangentBundle.symmL_model_space (𝕜 := ℝ) q.1 x).trans ContinuousLinearMap.one_def
  simp only [CotangentBundle.trivializationAt_mk_snd,hInv,ContinuousLinearMap.comp_id]
  exact continuousAt_snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
private theorem continuous_fixedBoundaryPullbackCotangent
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) :
    Continuous (fun q : M × (W →L[ℝ] ℝ) ↦
      (⟨q.1,q.2.comp (mfderiv I 𝓘(ℝ, W) i q.1)⟩ : CotangentBundle I M)) := by
  let b (q : M × (W →L[ℝ] ℝ)) : CotangentBundle 𝓘(ℝ, W) W := ⟨i q.1,q.2⟩
  have hb : ContMDiff (I.prod 𝓘(ℝ, W →L[ℝ] ℝ))
      (ModelWithCorners.prod 𝓘(ℝ, W) 𝓘(ℝ, W →L[ℝ] ℝ)) 0 b :=
    contMDiff_zero_iff.mpr (continuous_fixedBoundaryAmbientCotangentPair.comp
      ((i.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd))
  exact (CotangentBundle.contMDiff_mk_comp_mfderiv (g := (Prod.fst : M × (W →L[ℝ] ℝ) → M))
    (f := i) (fun _ ↦ rfl) hb contMDiff_fst i.contMDiff (by simp : (0 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuous

/-- Convert a continuous model covector to the literal intrinsic covector
using the original selected frame, not an arbitrary frame on a replacement
space. The ambient left inverse is used only to prove continuity. -/
theorem continuousOn_cobordismFixedBoundary_actualInverseFrameCotangent
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (η : ℂ → E →L[ℝ] ℝ) (hη : ContinuousOn η Ω) :
    ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z),
      (η z).comp (F.frame (stripParameter z.re, chordParameter z.im)).symm.toContinuousLinearMap⟩ :
        CotangentBundle I M)) Ω := by
  let q (z : ℂ) := (stripParameter z.re, chordParameter z.im)
  let v (z : ℂ) := stripMap u.map (ρ z)
  have hq : Continuous q := (continuous_stripParameter.comp Complex.continuous_re).prodMk
    ((continuous_projIcc (h := zero_le_one)).comp Complex.continuous_im)
  have hv : Continuous v := u.map.continuous.comp hq
  have hmat (z : ℂ) : Injective (F.matrix (q z)) := by
    intro x y heq
    apply (F.frame (q z)).injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp)
    exact (F.matrix_eq (q z) x).symm.trans (heq.trans (F.matrix_eq (q z) y))
  let R (z : ℂ) := cobordismFixedBoundary_smoothLeftInverse (F.matrix (q z))
  have hR : Continuous R :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.continuousOn.comp_continuous
      (F.matrix.continuous.comp hq) hmat
  refine ((continuous_fixedBoundaryPullbackCotangent i).comp_continuousOn
    (hv.continuousOn.prodMk (hη.clm_comp hR.continuousOn))).congr ?_
  intro z _
  apply CotangentBundle.ext (by rfl)
  intro w
  have he := cobordismFixedBoundary_smoothLeftInverse_left (F.matrix (q z)) (hmat z)
    ((F.frame (q z)).symm w)
  rw [F.matrix_eq (q z), (F.frame (q z)).apply_symm_apply] at he
  exact congrArg (η z) he.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The actual interior time derivative is continuous as an intrinsic
tangent field, not just as a map into a model normed space. -/
theorem continuousOn_cobordismFixedBoundary_actualTimeTangent :
    ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z),
      mfderiv 𝓘(ℝ, Point) I (stripMap u.map) (ρ z) dt⟩ : TangentBundle I M)) Ω := by
  let lift (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Point)).symm (ρ z, dt)
  have hl : Continuous lift := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Point)).symm.continuous.comp
    (Complex.equivRealProdCLM.continuous.prodMk continuous_const)
  have h : ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z),
      mfderivWithin 𝓘(ℝ, Point) I (stripMap u.map) closedStrip (ρ z) dt⟩ : TangentBundle I M)) Ω :=
    (u.smooth.continuousOn_tangentMapWithin (by simp)
      fixedBoundaryCokernel_uniqueDiff.uniqueMDiffOn).comp hl.continuousOn
        (fun z hz ↦ show ρ z ∈ closedStrip from Ioo_subset_Icc_self (show ρ z ∈ openStrip from hz))
  refine h.congr ?_
  intro z hz
  have hN : closedStrip ∈ 𝓝 (ρ z) :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds (show ρ z ∈ openStrip from hz))
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  change (⟨stripMap u.map (ρ z), mfderiv 𝓘(ℝ, Point) I (stripMap u.map) (ρ z) dt⟩ : TangentBundle I M) =
    ⟨stripMap u.map (ρ z), mfderivWithin 𝓘(ℝ, Point) I (stripMap u.map) closedStrip (ρ z) dt⟩
  rw [mfderivWithin_of_mem_nhds hN]

end JainFirst.Pairwise
