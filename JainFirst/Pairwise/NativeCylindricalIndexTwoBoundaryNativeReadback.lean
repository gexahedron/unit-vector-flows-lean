module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhysicalReadout
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
public import JainFirst.NativePairedCompletedZeroRegularity
public import JainFirst.Floer.ConfinedMapEnergy
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.StripTubeValueReader

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Regularity with local physical readback, followed by literal native
strip packaging on the same nonlinear tube, fixed endpoints and weight. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance nativeCylindricalReadbackFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem cylindricalWeak_smooth_interior
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes)
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (r : ℝ) (hrS : r ≤ S.radius)
    (hcoeff : ∀ w ∈ openStrip, ∀ b ∈ ball (0 : E) r,
      principal w b = S.pairPrincipalInFrame D w b ∧ lower w b = S.pairZerothResidualInFrame D w b)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region) (hsmall : ‖S.fullBoundedValue b‖ < r)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re,z.im) x) (fun z x ↦ -lower (z.re,z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re,z.im)))
    (hprincipal : ContDiffOn ℝ ∞ (fun q : Point × E ↦ principal q.1 q.2)
      (openStrip ×ˢ ball (0 : E) r))
    (hlower : ContDiffOn ℝ ∞ (fun q : Point × E ↦ lower q.1 q.2)
      (openStrip ×ˢ ball (0 : E) r)) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) openStrip := by
  have hVal (w : Point) : S.fullBoundedValue b w ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff]
    exact ((S.fullBoundedValue b).norm_coe_le_norm w).trans_lt hsmall
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let W : Set (ℂ × E) := (Ω : Set ℂ) ×ˢ ball 0 r
  let q : ℂ × E → Point × E := fun z ↦ (e z.1, z.2)
  have hq : ContDiff ℝ ∞ q := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hqmap : MapsTo q W (openStrip ×ˢ ball (0 : E) r) := fun _ h ↦ h
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, S.fullBoundedValue b (e z)) ∈ W :=
    fun z hz ↦ ⟨hz, hVal (e z)⟩
  have hsquare : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      principal (e z) (S.fullBoundedValue b (e z)) *
        principal (e z) (S.fullBoundedValue b (e z)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [(hcoeff (e z) hz _ (hVal (e z))).1]
    exact pairPrincipal_square S (e z) _
      ((ball_subset_ball hrS) (hVal (e z)))
  have hsub : (Ω : Set ℂ) ⊆ complexClosedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hc : ContDiffOn ℝ ∞ (fun z : ℂ ↦ S.fullBoundedValue b (e z)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := W)
      (J := fun z x ↦ principal (e z) x) (η := fun z x ↦ -lower (e z) x)
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hprincipal.comp hq.contDiffOn hqmap)
      (hlower.comp hq.contDiffOn hqmap).neg hgraph hsquare (hWeak.mono hsub)
  have hback : MapsTo e.symm openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ openStrip
    simpa only [e.apply_symm_apply] using hw
  have hv := hc.comp e.symm.contDiff.contDiffOn hback
  have hvalue : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) openStrip := by
    simpa only [Function.comp_def, e.apply_symm_apply] using hv
  refine ⟨hvalue, ?_⟩
  have hp := S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hvalue).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue b w)) openStrip
      (closedStrip ×ˢ ball (0 : E) S.radius) from
      fun w hw ↦ ⟨Ioo_subset_Icc_self hw, (ball_subset_ball hrS)
        (hVal w)⟩)
  exact hp.congr fun w hw ↦ S.stripMap_eq_tube_fullBoundedValue hb (Ioo_subset_Icc_self hw)

private theorem cylindricalWeak_classicalEquation
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes)
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (r : ℝ)
    (hprincipal : ContDiffOn ℝ ∞ (fun q : Point × E ↦ principal q.1 q.2)
      (openStrip ×ˢ ball (0 : E) r))
    (hlower : ContDiffOn ℝ ∞ (fun q : Point × E ↦ lower q.1 q.2)
      (openStrip ×ˢ ball (0 : E) r))
    (b : StripW1p δ planes 4) (hsmall : ‖S.fullBoundedValue b‖ < r)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re, z.im) x) (fun z x ↦ -lower (z.re, z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re, z.im))) :
    ∀ w ∈ openStrip,
      fderiv ℝ (S.fullBoundedValue b : Point → E) w (1, 0) +
        principal w (S.fullBoundedValue b w)
          (fderiv ℝ (S.fullBoundedValue b : Point → E) w (0, 1)) +
        lower w (S.fullBoundedValue b w) = 0 := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let ξ : Point → E := S.fullBoundedValue b
  let f : ℂ → E := fun z ↦ ξ (e z)
  have hsub : (Ω : Set ℂ) ⊆ complexClosedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hξi : ContDiffOn ℝ 1 ξ openStrip := (hξ.of_le (by simp)).mono
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hf : ContDiffOn ℝ 1 f (Ω : Set ℂ) := hξi.comp e.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hgraph : MapsTo (fun z : ℂ ↦ (e z, f z)) (Ω : Set ℂ)
      (openStrip ×ˢ ball (0 : E) r) := by
    intro z hz
    refine ⟨hz, ?_⟩
    rw [mem_ball_zero_iff]
    exact ((S.fullBoundedValue b).norm_coe_le_norm (e z)).trans_lt hsmall
  have harg : ContinuousOn (fun z : ℂ ↦ (e z, f z)) (Ω : Set ℂ) :=
    e.continuous.continuousOn.prodMk hf.continuousOn
  have hJ := hprincipal.continuousOn.comp harg hgraph
  have hη := (hlower.continuousOn.comp harg hgraph).neg
  have hc := (isWeakCauchyRiemannOn_iff_of_contDiffOn hf hJ hη).mp (hWeak.mono hsub)
  intro w hw
  let z := e.symm w
  have hz : z ∈ (Ω : Set ℂ) := by
    change e (e.symm w) ∈ openStrip
    simpa only [e.apply_symm_apply] using hw
  have hξd : DifferentiableAt ℝ ξ w :=
    (hξi.differentiableOn one_ne_zero w hw).differentiableAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
  have hξde : DifferentiableAt ℝ ξ (e z) := by simpa only [z, e.apply_symm_apply] using hξd
  have hd : fderiv ℝ f z = (fderiv ℝ ξ (e z)).comp e.toContinuousLinearMap := by
    exact (hξde.hasFDerivAt.comp z e.hasFDerivAt).fderiv
  have h := hc z hz
  rw [hd] at h
  change fderiv ℝ ξ (e z) (e 1) + principal (e z) (ξ (e z))
    (fderiv ℝ ξ (e z) (e Complex.I)) = -lower (e z) (ξ (e z)) at h
  have he : e z = w := e.apply_symm_apply w
  rw [he] at h
  simp only [e, Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] at h
  exact add_eq_zero_iff_eq_neg.mpr h

section FinalEngine

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M}
  [I.Boundaryless]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {D : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The actual local readbacks at either physical edge suffice for weak
regularity. The three original physical charts need not be replaced by a
single globally smooth finite feature formula. The original weighted
source and the true pointwise physical PDE are retained. -/
theorem cylindrical_completedWeakZero_regular_of_localReadbacks
    (C : AmbientGeometry (A := A) D)
    (S : SpatialStripTube I (M := M) δ planes)
    (hσ : form.IsNondegenerate)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ (j₀ : N₀ → M))
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ (j₁ : N₁ → M))
    (hdim₀ : 2 * Module.finrank ℝ B₀ = Module.finrank ℝ E)
    (hdim₁ : 2 * Module.finrank ℝ B₁ = Module.finrank ℝ E)
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (r : ℝ) (hr : 0 < r) (hrS : r ≤ S.radius)
    (hprincipal : ContDiffOn ℝ ∞ (fun q : Point × E ↦ principal q.1 q.2)
      (openStrip ×ˢ ball (0 : E) r))
    (hlower : ContDiffOn ℝ ∞ (fun q : Point × E ↦ lower q.1 q.2)
      (openStrip ×ˢ ball (0 : E) r))
    (hcoeff : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) r,
      principal w x = S.pairPrincipalInFrame D w x ∧ lower w x = S.pairZerothResidualInFrame D w x)
    (hδ : 0 ≤ δ) (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsmall : ‖S.fullBoundedValue b‖ < r)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re, z.im) x) (fun z x ↦ -lower (z.re, z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)))
    (hsupport₀ : ∀ s : ℝ, stripMap (S.map b) (s, 0) ∈ range j₀)
    (hsupport₁ : ∀ s : ℝ, stripMap (S.map b) (s, 1) ∈ range j₁)
    (hLocalRead : ∀ w ∈ closedStrip,
      ContMDiffWithinAt 𝓘(ℝ,Point) I ∞ (stripMap (S.map b)) closedStrip w →
      ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip w) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) closedStrip ∧
      (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ (S.fullBoundedValue b : Point → E) ∧
      b ∈ S.core ∧ (∀ w ∈ openStrip, stripResidual D (S.map b) w = 0) := by
  have hinterior := cylindricalWeak_smooth_interior (S := S) (principal := principal) (lower := lower)
    (r := r) (hrS := hrS) (hcoeff := hcoeff) (b := b) (hb := hb)
    (hsmall := hsmall) (hWeak := hWeak) hprincipal hlower
  have hboundary₀ := weak_physical_smooth_at_boundary (C := C) (S := S)
    (principal := principal) (lower := lower) (r := r) (hr := hr) (hrS := hrS)
    (hcoeff := hcoeff) (b := b) (hb := hb) (hsmall := hsmall) (hWeak := hWeak)
    hσ j₀ hLag₀ hdim₀ false (by simpa [stripBoundaryTime] using hsupport₀)
  have hboundary₁ := weak_physical_smooth_at_boundary (C := C) (S := S)
    (principal := principal) (lower := lower) (r := r) (hr := hr) (hrS := hrS)
    (hcoeff := hcoeff) (b := b) (hb := hb) (hsmall := hsmall) (hWeak := hWeak)
    hσ j₁ hLag₁ hdim₁ true (by simpa [stripBoundaryTime] using hsupport₁)
  have hphysical : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) closedStrip := by
    intro w hw
    rcases w with ⟨s, t⟩
    change 0 ≤ t ∧ t ≤ 1 at hw
    rcases eq_or_lt_of_le hw.1 with h0 | h0
    · subst t
      exact hboundary₀ s
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · subst t
      exact hboundary₁ s
    have hi : (s, t) ∈ openStrip := ⟨h0, h1⟩
    exact ((hinterior.2 _ hi).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hi)).contMDiffWithinAt
  have hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip :=
    fun w hw ↦ hLocalRead w hw (hphysical w hw)
  have hraw := S.fullBoundedValue_rawJet_of_contDiffOn hδ b hξ
  have hcore := S.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ
  refine ⟨hξ, hphysical, hraw, hcore, ?_⟩
  have hclass := cylindricalWeak_classicalEquation S principal lower r hprincipal hlower b hsmall hξ hWeak
  intro w hw
  apply (S.frame b w).injective
  rw [_root_.map_zero, S.frame_stripResidual_eq_pairCoefficients D hcore
    (S.fullBoundedValue b) hξ hraw hw]
  have hv : S.fullBoundedValue b w ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff]
    exact ((S.fullBoundedValue b).norm_coe_le_norm w).trans_lt hsmall
  have hClosed : closedStrip ∈ 𝓝 w :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  rw [← (hcoeff w hw _ hv).1, ← (hcoeff w hw _ hv).2,
    fderivWithin_of_mem_nhds hClosed]
  exact hclass w hw


end FinalEngine

section NativeStrip

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {planes P Q : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}

/-- The smooth corrected map with the actual curved traces and geometric
L² velocity is literally a strip with the original two full parametrized
end chords. The energy proof uses only the corrected map's compact image,
not compactness of the cylindrical target. -/
theorem cylindricalSplice_nativeStrip_of_geometricReadback
    (u : Strip A middle output) (v : Strip A input middle)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4)
    (hx : x ∈ U.region) (hδ : 0 ≤ δ)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ)
    (hTube : U.tube = DirectSplice.tube ψ S T eL eR ℓ)
    (hS : S.map 0 = u.map) (hT : T.map 0 = v.map)
    (hTrace : ∀ side s, ∀ x ∈ ball (0 : E) U.radius,
      x ∈ planes side s → U.tube ((s,(if side then (1 : ℝ) else 0)),x) ∈ (if side then L₁ else L₀))
    (hPhysical : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (U.map x)) closedStrip)
    (hEq : ∀ w ∈ openStrip, stripResidual A (U.map x) w = 0)
    (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W)
    (normalize : W → M) {O : Set W} (hO : IsOpen O)
    (hNormalize : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize O)
    (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)
    (hds : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (U.map x)) z (1,0)) 2 ν) :
    ∃ g : Strip A input output, g.map = U.map x := by
  obtain ⟨hOut,hIn⟩ := cylindricalSplice_compactMap_outerEnds S T U x ψ eL eR ℓ hTube
  have hOutput (t : ChordInterval) : U.map x (chordStart,t) = output.val t :=
    (hOut t).trans (by rw [hS]; exact u.atOutput t)
  have hInput (t : ChordInterval) : U.map x (chordFinish,t) = input.val t :=
    (hIn t).trans (by rw [hT]; exact v.atInput t)
  have hBoundary (side : Bool) (c : ChordInterval) :
      U.map x (c,if side then chordFinish else chordStart) ∈ (if side then L₁ else L₀) := by
    let t : ChordInterval := if side then chordFinish else chordStart
    have hE := stripEndHomeomorph.apply_symm_apply c
    generalize he : stripEndHomeomorph.symm c = q at hE
    cases q using EReal.rec with
    | bot =>
      rw [stripEndHomeomorph_bot] at hE
      rw [← hE,hOutput]
      cases side
      · exact output.property.1
      · exact output.property.2.1
    | top =>
      rw [stripEndHomeomorph_top] at hE
      rw [← hE,hInput]
      cases side
      · exact input.property.1
      · exact input.property.2.1
    | coe s =>
      rw [stripEndHomeomorph_coe] at hE
      rw [← hE]
      have ht' : chordParameter ((if side then (1 : ℝ) else 0)) = t := by cases side <;> apply projIcc_of_mem
      simpa only [stripMap,ht',t] using
        U.stripMap_mem_originalTrace_of_region hδ hx (fun side ↦ if side then L₁ else L₀) hTrace side s
  have hEnergy := Floer.ConfinedMapEnergy.stripFiniteEnergy_of_longitudinal_memLp A i normalize hO hNormalize
    hImage hLeft (U.map x) hPhysical hEq hds
  exact ⟨{ map := U.map x
           atOutput := hOutput
           atInput := hInput
           atLower := hBoundary false
           atUpper := hBoundary true
           smooth := hPhysical
           equation := hEq
           finiteEnergy := hEnergy },rfl⟩

end NativeStrip

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindrical_completedWeakZero_regular_of_localReadbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindrical_completedWeakZero_regular_of_localReadbacks

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_nativeStrip_of_geometricReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_nativeStrip_of_geometricReadback
