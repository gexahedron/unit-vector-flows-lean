module

public import JainFirst.Validation.OriginalCompactEndTailWeak
public import JainFirst.Validation.OriginalCompactEndCentreLongitudinal
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import JainFirst.Native.StripAnalysis.ComplexWeak
import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! Recover the original signed compact-end tail, not a second correction.
The small coefficient domain is used only along the actual graph. The
boundary theorem reads native coefficients at the solved parameter. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuation JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.CompactEndFrames JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.CompactEndResidual JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 400000

local instance compactEndNativeFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [Fintype E] {R : RoundTrip E}
  {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R} {δ : ℝ}
  {W : JainFirst.Unconditional.CompactEndFrames.Family m e δ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Amb" => (Dart E → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures
  (Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → Vec3))
local instance compactEndNativeJet : ProperSpace (Feature × (Point →L[ℝ] Feature)) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Feature × (Point →L[ℝ] Feature))

private theorem increment_smooth (B : Fields W) (l : ℝ) (hl : W.start ≤ l)
    {x : StripW1p δ (W.equation l hl).planes 4}
    (hx : x ∈ (W.equation l hl).tube.region) {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1)
    (hval : ∀ z : Point, ‖((W.equation l hl).tube.fullBoundedValue x z,σ)‖ < B.r)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ B.principal ((W.equation l hl).background (z.re,z.im),v,σ))
      (fun z v ↦ -B.zeroth ((W.equation l hl).background (z.re,z.im),v,σ))
      (fun z ↦ (W.equation l hl).tube.fullBoundedValue x (z.re,z.im))) :
    ContMDiffOn 𝓘(ℝ,Point) (sphereProductModel (Dart E)) ∞
      (stripMap ((W.equation l hl).tube.map x)) Floer.closedStrip := by
  let S := W.equation l hl
  let D := R.datum (e.length + σ)
  have hv (z : Point) : S.tube.fullBoundedValue x z ∈ ball 0 B.r :=
    mem_ball_zero_iff.mpr ((_root_.norm_fst_le (S.tube.fullBoundedValue x z,σ)).trans_lt (hval z))
  have hσr : ‖σ‖ < B.r :=
    (_root_.norm_snd_le (S.tube.fullBoundedValue x (0 : Point),σ)).trans_lt (hval 0)
  let ι : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re,z.im) ∈ Floer.openStrip},
    isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × Fibre) := (Ω : Set ℂ) ×ˢ ball 0 B.r
  let feature (r : ℂ × Fibre) := (S.background (r.1.re,r.1.im),r.2,σ)
  have hBgSmooth := S.background_smooth.mono
    (show Floer.openStrip ⊆ Floer.closedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hbg : ContDiffOn ℝ ∞
      (fun z : ℂ ↦ S.background (z.re, z.im)) (Ω : Set ℂ) :=
    hBgSmooth.comp ι.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hfeature : ContDiffOn ℝ ∞ feature V :=
    (hbg.comp contDiff_fst.contDiffOn (fun (r : ℂ × Fibre) (hr : r ∈ V) ↦ hr.1)).prodMk
      (contDiff_snd.contDiffOn.prodMk contDiffOn_const)
  have hmaps : MapsTo feature V (B.U ×ˢ ball (0 : Fibre × ℝ) B.r) := by
    intro r hr
    refine ⟨B.contains (S.background_mem (r.1.re,r.1.im)), mem_ball_zero_iff.mpr ?_⟩
    change ‖(r.2,σ)‖ < B.r
    rw [Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hr.2) hσr
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, S.tube.fullBoundedValue x (z.re,z.im)) ∈ V :=
    fun z hz ↦ ⟨hz,hv _⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      B.principal (S.background (z.re,z.im),S.tube.fullBoundedValue x (z.re,z.im),σ) *
        B.principal (S.background (z.re,z.im),S.tube.fullBoundedValue x (z.re,z.im),σ) =
          -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [(B.native l hl (z.re,z.im) hz _ (hv (z.re,z.im)) σ hσ).1]
    exact S.tube.continuationPrincipalInFrame_mul_self D (z.re,z.im)
      (S.tube.value_ball hx (closedStripValuePoint (z.re,z.im)))
  have hi := hWeak.mono
    (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞
      (fun z : ℂ ↦ S.tube.fullBoundedValue x (z.re, z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ B.principal (S.background (z.re, z.im), v, σ))
      (η := fun z v ↦ -B.zeroth (S.background (z.re, z.im), v, σ))
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (B.principal_smooth.comp hfeature hmaps)
      (B.zeroth_smooth.comp hfeature hmaps).neg hgraph hJ2 hi
  have hback : MapsTo ι.symm Floer.openStrip (Ω : Set ℂ) := by
    intro w hw
    change ι (ι.symm w) ∈ Floer.openStrip
    simpa only [ι.apply_symm_apply] using hw
  have hp := hc.comp ι.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞
    (fun w ↦ S.tube.fullBoundedValue x (ι (ι.symm w))) Floer.openStrip at hp
  have hcoord : ContDiffOn ℝ ∞ (S.tube.fullBoundedValue x : Point → Fibre) Floer.openStrip := by
    simpa only [ι.apply_symm_apply] using hp
  have htube := S.tube.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hcoord).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.tube.fullBoundedValue x w)) Floer.openStrip
      (Floer.closedStrip ×ˢ ball (0 : Fibre) S.tube.radius) from fun w hw ↦
        ⟨Ioo_subset_Icc_self hw, S.tube.value_ball hx (closedStripValuePoint w)⟩)
  have hInterior : ContMDiffOn 𝓘(ℝ,Point) (sphereProductModel (Dart E)) ∞
      (stripMap (S.tube.map x)) Floer.openStrip :=
    htube.congr fun w hw ↦ S.tube.stripMap_eq_tube_fullBoundedValue hx (Ioo_subset_Icc_self hw)
  -- No equality on a larger coefficient ball is needed to change the weak equation.
  have hNative : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ S.tube.continuationPrincipalInFrame D (z.re,z.im) v)
      (fun z v ↦ -S.tube.continuationZerothResidualInFrame D (z.re,z.im) v)
      (fun z ↦ S.tube.fullBoundedValue x (z.re,z.im)) := by
    refine (TauCeti.isWeakCauchyRiemannOn_congr_ae ?_ ?_).mp hWeak
    · filter_upwards [ae_restrict_mem
        (show IsOpen (interior complexClosedStrip) from isOpen_interior).measurableSet] with z hz
      rw [interior_complexClosedStrip] at hz
      exact (B.native l hl (z.re,z.im) hz _ (hv (z.re,z.im)) σ hσ).1
    · filter_upwards [ae_restrict_mem
        (show IsOpen (interior complexClosedStrip) from isOpen_interior).measurableSet] with z hz
      rw [interior_complexClosedStrip] at hz
      exact congrArg Neg.neg (B.native l hl (z.re,z.im) hz _ (hv (z.re,z.im)) σ hσ).2
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  have := R.transverse.low_manifold
  have := R.transverse.high_manifold
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding R.transverse.low.embedding
    R.transverse.nondegenerate.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding R.transverse.high.embedding
    R.transverse.nondegenerate.2.1.isSmoothEmbedding
  have e₀ : range ⇑j₀ = R.lower := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
      using R.transverse.low_support
  have e₁ : range ⇑j₁ = R.upper := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
      using R.transverse.high_support
  exact fixedContinuation_physicalSmooth_closedStrip S.tube x hx D
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (S.tube.continuationPrincipalInFrame D) (S.tube.continuationZerothResidualInFrame D)
    (fun _ _ _ _ ↦ ⟨rfl,rfl⟩) hNative j₀ j₁
    (by simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using R.transverse.nondegenerate.1)
    (by simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using R.transverse.nondegenerate.2.1)
    (fun s ↦ by rw [e₀, e₁]; exact S.full_sides x hx s) hInterior

private theorem increment_pointwise (B : Fields W) (l : ℝ) (hl : W.start ≤ l)
    {x : StripW1p δ (W.equation l hl).planes 4}
    (hx : x ∈ (W.equation l hl).tube.core) {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1)
    (hval : ∀ z : Point, ‖((W.equation l hl).tube.fullBoundedValue x z,σ)‖ < B.r)
    (hzero : W.joint l hl (x,σ) = 0) :
    ∀ z ∈ Floer.openStrip,
      continuationNativeResidual (R.datum (e.length+σ)) ((W.equation l hl).tube.map x) z = 0 := by
  let S := W.equation l hl
  have hFormula := W.physical l hl x hx σ hσ
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hMem : ∀ᵐ z ∂ν, z ∈ Floer.openStrip := ae_restrict_mem hOpen.measurableSet
  obtain ⟨ξ, hξ, hjet⟩ := S.tube.core_realized hx
  let ψ (z : Point) :=
    fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
      B.principal (S.background z, ξ z, σ) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
      B.zeroth (S.background z, ξ z, σ)
  have hv (z : Point) (hz : z ∈ Floer.openStrip) : ‖(ξ z,σ)‖ < B.r := by
    rw [← S.tube.fullBoundedValue_smooth ξ x hξ hjet (z := z) (Ioo_subset_Icc_self hz)]
    exact hval z
  have hψ (z : Point) (hz : z ∈ Floer.openStrip) :
      S.tube.frame x z (continuationNativeResidual (R.datum (e.length+σ)) (S.tube.map x) z) =
        ψ z := by
    have h := S.tube.frame_continuationResidual_eq_coefficients
      (R.datum (e.length+σ)) hx ξ hξ hjet hz
    have hh := B.native l hl z hz (ξ z)
      (mem_ball_zero_iff.mpr ((_root_.norm_fst_le (ξ z,σ)).trans_lt (hv z hz))) σ hσ
    rwa [← hh.1, ← hh.2] at h
  have hAE : ψ =ᵐ[ν] (fun _ ↦ 0) := by
    rw [hzero] at hFormula
    filter_upwards [hFormula, hMem, Lp.coeFn_zero Fibre 4 ν] with z hFormula hz h₀
    rw [h₀, Pi.zero_apply, hψ z hz] at hFormula
    exact (smul_eq_zero.mp hFormula.symm).resolve_left (Real.exp_ne_zero _)
  have hFeat : ContinuousOn (fun z ↦ (S.background z, ξ z, σ)) Floer.openStrip :=
    S.background.continuous.continuousOn.prodMk
      ((hξ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)).prodMk continuousOn_const)
  have hdom : MapsTo (fun z ↦ (S.background z, ξ z, σ)) Floer.openStrip
      (B.U ×ˢ ball (0 : Fibre × ℝ) B.r) :=
    fun z hz ↦ ⟨B.contains (S.background_mem z), mem_ball_zero_iff.mpr (hv z hz)⟩
  have hξ₁ : ContDiffOn ℝ 1 ξ Floer.closedStrip := hξ.of_le (by simp)
  have hdc : ContinuousOn (fderivWithin ℝ ξ Floer.closedStrip) Floer.openStrip :=
    (hξ₁.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hcp : ContinuousOn ψ Floer.openStrip :=
    ((hdc.clm_apply continuousOn_const).add
      ((B.principal_smooth.continuousOn.comp hFeat hdom).clm_apply
        (hdc.clm_apply continuousOn_const))).add (B.zeroth_smooth.continuousOn.comp hFeat hdom)
  have he := Measure.eqOn_open_of_ae_eq hAE hOpen hcp continuousOn_const
  intro z hz
  apply (S.tube.frame x z).injective
  rw [hψ z hz, he hz, _root_.map_zero]

local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

/-- The original corrected member on either compact broken end is a genuine
native finite-energy strip at its own positive solved length. The same coordinate
lies in the smooth core. No measured index or dependence on length is asserted. -/
theorem Tail.eventually_native_read
    {P : FixedTest W} {hδ : 0 ≤ δ} {M : ℝ} (Q : Tail P hδ M)
    (hd : 0 < δ) (hw : BaseWeight R δ) :
    ∀ᶠ l in atTop, ∀ h : Q.start ≤ l,
      (Q.state l h).1 ∈ (W.equation l (P.start_le.trans (Q.start_le.trans h))).tube.core ∧
        ∃ v : CompactEndResidual.Relative R (Q.length l h) e.input e.output, v.map = Q.read l h := by
  obtain ⟨B⟩ := exists_fields W
  filter_upwards [Q.eventually_weak_at_actual_increment B,
    eventually_preglue_longitudinal_two m e hδ hw] with l hW hL h
  obtain ⟨hval,hWeak⟩ := hW h
  let hl := P.start_le.trans (Q.start_le.trans h)
  let S := W.equation l hl
  let A := W.coefficients
  let x := (Q.state l h).1
  let σ := (Q.state l h).2
  have hx : x ∈ S.tube.region := (Q.corrected l h).1
  have hσ : σ ∈ Ioo (-1 : ℝ) 1 := (Q.corrected l h).2.1
  have hzero : W.joint l hl (x,σ) = 0 := (Q.corrected l h).2.2.2.2.1
  have hSmooth := increment_smooth B l hl hx hσ hval hWeak
  have hRead : ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : Fibre) S.tube.radius,
      A.readout (stripMap S.features z, v) = J (S.tube.tube (z, v)) :=
    fun z hz v hv ↦ S.readout_tube z hz v (ball_subset_ball S.tube_radius.le hv)
  have hξ := S.tube.continuation_value_smooth_of_physicalSmooth J S.features
    S.features_smooth A.readout A.readout_smooth hRead hx hSmooth
  have hCore := S.tube.mem_core_of_fullBoundedValue_contDiffOn hδ hx hξ
  have hEq := increment_pointwise B l hl hCore hσ hval hzero
  have hds := S.tube.continuation_memLp_physicalLongitudinal_anchored_two hd x hx hξ
    S.features S.features_smooth A.readout A.readout_smooth J hRead
    (max A.jetBound 0) (le_max_right _ _)
    (fun z hz ↦ (W.jet l hl z hz).trans (le_max_left _ _))
    (by rw [S.centre_map]; exact hL)
  have hIncl : ⇑J = sphereProductInclusion (Dart E) := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hImage : range ⇑J ⊆ (sphereProductAmbientOpen (Dart E) : Set Amb) := by
    rw [hIncl]
    rintro _ ⟨y, rfl⟩
    exact sphereProductInclusion_mem_ambientOpen (Dart E) y
  have hLeft : LeftInverse (sphereProductNormalize (Dart E)) ⇑J := by
    rw [hIncl]
    exact sphereProductNormalize_inclusion (Dart E)
  have hEnergy := compactRelative_finiteEnergy_of_longitudinal_memLp
    R.forward R.reverse R.bf R.br J (sphereProductNormalize (Dart E))
    (sphereProductAmbientOpen (Dart E)).isOpen (contMDiffOn_sphereProductNormalize (Dart E))
    hImage hLeft (e.length+σ) R.c (S.tube.map x) hSmooth hEq hds
  have hSides (c : ChordInterval) :
      S.tube.map x (c, chordStart) ∈ R.lower ∧ S.tube.map x (c, chordFinish) ∈ R.upper := by
    obtain ⟨r, rfl⟩ := stripParameterHomeomorph.surjective c
    induction r using EReal.rec with
    | bot =>
      rw [stripParameterHomeomorph_bot, (S.full_ends x chordStart).1, (S.full_ends x chordFinish).1]
      exact ⟨e.output.property.1, e.output.property.2.1⟩
    | coe s =>
      rw [stripParameterHomeomorph_coe]
      exact S.full_sides x hx s
    | top =>
      rw [stripParameterHomeomorph_top, (S.full_ends x chordStart).2, (S.full_ends x chordFinish).2]
      exact ⟨e.input.property.1, e.input.property.2.1⟩
  exact ⟨hCore, ⟨S.tube.map x, fun t ↦ (S.full_ends x t).1, fun t ↦ (S.full_ends x t).2,
    fun c ↦ (hSides c).1, fun c ↦ (hSides c).2, hSmooth, hEq, hEnergy⟩, rfl⟩

end JainFirst.Unconditional.CompactEndCoverage

/-- info: 'JainFirst.Unconditional.CompactEndCoverage.Tail.eventually_native_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactEndCoverage.Tail.eventually_native_read
