module
public import JainFirst.Unconditional.MovingEndCoverage.Exterior

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingGeometry
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Validation.CompositionFixedPrincipal
import all JainFirst.Validation.CompositionAugmentedCoefficients
public import JainFirst.Unconditional.ContinuationBreakingTraces.Moving
public import JainFirst.Validation.CompositionRestoredRows

/-! Recover both traces in the moving reference equation by undoing its actual clock. -/

@[expose] public noncomputable section

open Filter Function Manifold Module Matrix MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.MovingEndCoverage

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter continuous_lengthShift)
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
  (exists_uniformCompactNativeTube_natural FullFibreReadoutNatural)
open JainFirst.Validation.CompositionBoundedHamiltonian
open JainFirst.Validation.CompositionFixedPrincipal
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionCommonCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 11000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "Λ" => HilbertParameters
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (D → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => ReferenceFeature D
local notation "Jet" => (F × (Pt →L[ℝ] F))
local notation "Matrices" => (Bool ⊕ D → M3)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance endCoverageTubeBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance endCoverageTubeJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Pt →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable {rW : ℝ} {hrW : 0 < rW} (W : NativeCylindricalTestWindow hrW)

open JainFirst.Unconditional.ContinuationNearbyCoordinates


variable (forward : Bool) (T₀ : ℝ)
local notation "phaseAt" f:max => relativeFiniteClock forward 0 (T₀,endClock (f))
local notation "Read" B:max => endReadout W forward T₀ (B)
theorem end_side_iff (B : BraneData Model Target) {Kb : Set Target} {K' : Set Base}
    {baseReadout : Base × Fibre → Ambient} {r : ℝ}
    {form : SmoothTwoForm Model Target} {A : FixedCoefficients incl F}
    (H : ∀ (f : Fibre → Target) (φ : Base) (Q : Submodule ℝ Fibre), φ ∈ K' →
      ContMDiffOn 𝓘(ℝ, Fibre) Model ∞ f (ball 0 A.radius) →
      InjOn f (ball 0 A.radius) →
      (∀ q ∈ ball (0 : Fibre) A.radius, Injective (mfderiv 𝓘(ℝ, Fibre) Model f q)) →
      (∀ q ∈ ball (0 : Fibre) A.radius, incl (f q) = baseReadout (φ, q)) →
      f 0 ∈ Kb →
      finrank ℝ Q = finrank ℝ B.modelSpace →
      (∀ q ∈ (Q : Set Fibre) ∩ ball 0 A.radius, f q ∈ B.support) →
      ∀ v ∈ ball (0 : Fibre) r, f v ∈ B.support → v ∈ Q)
    (hrr : r ≤ A.radius) (hread : A.readout = Read baseReadout)
    {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData Model Target}
    {input output : C(ChordInterval, Target)} {centre : C(Sq, Target)}
    (Ws : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {z : Pt} (hz : z ∈ Floer.closedStrip) {τ : ℝ} (hτ : (phaseAt (stripMap Ws.features z)) = τ)
    (hK' : (stripMap Ws.features z).2 ∈ K')
    (Q : Submodule ℝ Fibre) (hdim : finrank ℝ Q = finrank ℝ B.modelSpace)
    (S : Set Target) (hS : ∀ y, y ∈ S ↔ planarGaugeMotion W (-τ) y ∈ B.support)
    (hfwd : ∀ q, q ∈ Q → q ∈ ball (0 : Fibre) A.radius → Ws.tube.tube (z, q) ∈ S)
    (hcentre : planarGaugeMotion W (-τ) (Ws.tube.tube (z, 0)) ∈ Kb) :
    ∀ v ∈ ball (0 : Fibre) r, (Ws.tube.tube (z, v) ∈ S ↔ v ∈ Q) := by
  intro v hv
  let d := planarGaugeDiffeomorph (D := D) W (-τ)
  let f : Fibre → Target := fun q ↦ d (Ws.tube.tube (z, q))
  constructor
  · intro hmem
    refine H f (stripMap Ws.features z).2 Q hK' ?_ ?_ ?_ ?_ hcentre hdim ?_ v hv
      ((hS _).1 hmem)
    · exact d.contMDiff.comp_contMDiffOn (fibre_contMDiffOn Ws hz)
    · intro a ha b hb hab
      exact fibre_injOn Ws z ha hb (d.injective hab)
    · intro q hq
      have hfq : MDifferentiableAt 𝓘(ℝ, Fibre) Model (fun v ↦ Ws.tube.tube (z, v)) q :=
        (((fibre_contMDiffOn Ws hz) q hq).contMDiffAt (isOpen_ball.mem_nhds hq)).mdifferentiableAt
          (by simp)
      have hdq : MDifferentiableAt Model Model d (Ws.tube.tube (z, q)) :=
        d.contMDiff.mdifferentiableAt (by simp)
      change Injective (mfderiv 𝓘(ℝ, Fibre) Model (d ∘ fun v ↦ Ws.tube.tube (z, v)) q)
      rw [mfderiv_comp q hdq hfq]
      intro a b hab
      exact fibre_mfderiv_injective Ws z hq (planarGaugeDiffeomorph_mfderiv_injective W _ _ hab)
    · intro q hq
      change incl (planarGaugeMotion W (-τ) (Ws.tube.tube (z, q))) = _
      rw [← planarGaugeAmbientMotion_inclusion, fibre_readout Ws hz hq, hread]
      change planarGaugeAmbientMotion W (-τ) (planarGaugeAmbientMotion W
        (phaseAt (stripMap Ws.features z)) (baseReadout ((stripMap Ws.features z).2, q))) = _
      rw [hτ, planarGaugeAmbientMotion_neg_cancel]
    · intro q hq
      exact (hS _).1 (hfwd q hq.1 hq.2)
  · intro hvQ
    exact hfwd v hvQ (ball_subset_ball hrr hv)

theorem end_trace_radius {A : FixedCoefficients incl F} (N : EndBounds (D := D))
    (hset : A.featureSet = range N.clock ×ˢ N.frameSet) (hread : A.readout = Read N.readout)
    (B : BraneData Model Target) [B.model.Boundaryless] [IsManifold B.model ∞ B.carrier]
    (hB : IsSmoothEmbedding B.model Model ∞ B.embedding) (hclosed : IsClosed B.support) :
    ∃ r > (0 : ℝ), r ≤ A.radius ∧
    ∀ {form : SmoothTwoForm Model Target}
      {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set Target}
      {lowerBrane upperBrane : ChordInterval → BraneData Model Target}
      {input output : C(ChordInterval, Target)} {centre : C(Sq, Target)}
      (Ws : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      {z : Pt} (_hz : z ∈ Floer.closedStrip) {τ : ℝ} (_hτ : (phaseAt (stripMap Ws.features z)) = τ)
      (Q : Submodule ℝ Fibre) (_hdim : finrank ℝ Q = finrank ℝ B.modelSpace)
      (S : Set Target) (_hS : ∀ y, y ∈ S ↔ planarGaugeMotion W (-τ) y ∈ B.support)
      (_hfwd : ∀ q, q ∈ Q → q ∈ ball (0 : Fibre) A.radius → Ws.tube.tube (z, q) ∈ S),
      ∀ v ∈ ball (0 : Fibre) r, (Ws.tube.tube (z, v) ∈ S ↔ v ∈ Q) := by
  let K' : Set Base := (fun f : F ↦ f.2) '' A.featureSet
  have hK' : IsCompact K' := A.featureSet_compact.image (by fun_prop)
  let g : Base → Ambient := fun b ↦ N.readout (b, 0)
  have hg : Continuous g := N.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hs : g '' K' ⊆ range incl := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨x, hx, _⟩ := N.actual f.2 (by rw [hset] at hf; exact hf.2)
    exact ⟨x, hx.trans (N.at_zero f.2 (by rw [hset] at hf; exact hf.2)).2.symm⟩
  let Kv : Set Target := incl ⁻¹' (g '' K')
  have hKv : IsCompact Kv :=
    (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding.isInducing.isCompact_preimage'
      (hK'.image hg) hs
  have hinj : ∀ b ∈ K',
      Injective ((fderiv ℝ N.readout (b, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre)) := by
    rintro _ ⟨f, hf, rfl⟩
    change Injective (fiberDerivative N.readout (f.2, 0))
    rw [(N.at_zero f.2 (by rw [hset] at hf; exact hf.2)).1]
    obtain ⟨x, -, e, he⟩ := N.actual f.2 (by rw [hset] at hf; exact hf.2)
    intro a b hab
    apply e.injective
    apply (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isImmersion.mfderiv_injective
      (by simp) x
    rw [← he, ← he]
    exact hab
  obtain ⟨r, hr, hrr, H⟩ := exists_uniform_traceRadius incl
    (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding B hB N.readout
    N.smooth hK' hinj (hKv.inter_right hclosed) inter_subset_right A.radius_pos
  refine ⟨r, hr, hrr, ?_⟩
  intro form K δ lower upper lowerBrane upperBrane input output centre Ws z hz τ hτ Q hdim S hS hfwd
  have hmem : (stripMap Ws.features z).2 ∈ K' :=
    ⟨_, Ws.features_mem (stripParameter z.1, chordParameter z.2), rfl⟩
  have h0 : (0 : Fibre) ∈ ball (0 : Fibre) A.radius := mem_ball_self A.radius_pos
  refine end_side_iff W forward T₀ B H hrr hread Ws hz hτ hmem Q hdim S hS hfwd
    ⟨?_, (hS _).1 (hfwd 0 Q.zero_mem h0)⟩
  refine ⟨_, hmem, ?_⟩
  symm
  rw [← planarGaugeAmbientMotion_inclusion, fibre_readout Ws hz h0, hread]
  change planarGaugeAmbientMotion W (-τ) (planarGaugeAmbientMotion W
    (phaseAt (stripMap Ws.features z)) (N.readout ((stripMap Ws.features z).2, 0))) = _
  rw [hτ, planarGaugeAmbientMotion_neg_cancel]

theorem end_actual_frame {A : FixedCoefficients incl F} (N : EndBounds (D := D))
    (hset : A.featureSet = range N.clock ×ˢ N.frameSet) (hread : A.readout = Read N.readout) :
    ∀ f ∈ A.featureSet, ∃ y : Target, A.readout (f, 0) = incl y ∧
      ∃ e : Fibre ≃L[ℝ] TangentSpace Model y,
        fiberDerivative A.readout (f, 0) =
          (mfderiv Model 𝓘(ℝ, Ambient) incl y).comp e.toContinuousLinearMap := by
  intro f hf
  obtain ⟨x, hx, e, he⟩ := N.actual f.2 (by rw [hset] at hf; exact hf.2)
  have hc : N.readout (f.2, 0) = incl x := (N.at_zero f.2 (by rw [hset] at hf; exact hf.2)).2.trans hx.symm
  have hd : fiberDerivative N.readout (f.2, 0) =
      (mfderiv Model 𝓘(ℝ, Ambient) incl x).comp e.toContinuousLinearMap := by
    rw [(N.at_zero f.2 (by rw [hset] at hf; exact hf.2)).1]
    exact ContinuousLinearMap.ext he
  let f' : ((ℝ × ℝ) × (ℝ × Base)) := ((0,0), phaseAt f,f.2)
  obtain ⟨y, hy, e', he'⟩ :=
    continuationPhysicalReadout_actual_frame W N.readout N.smooth f' x hc e hd
  rw [hread]
  refine ⟨y, hy, e', ?_⟩
  rw [← he']
  let g : Fibre → Ambient := fun u ↦ (Read N.readout) (f, u)
  have h₁ : HasFDerivAt g (fiberDerivative (Read N.readout) (f, 0)) 0 :=
    hasFDerivAt_fiberDerivative _ ((endReadout_smooth W forward T₀ N.smooth).differentiable
      (by simp) (f, 0))
  have h₂ : HasFDerivAt g (fiberDerivative (continuationPhysicalReadout W N.readout) (f', 0)) 0 :=
    hasFDerivAt_fiberDerivative _ ((contDiff_continuationPhysicalReadout W N.smooth).differentiable
      (by simp) (f', 0))
  exact h₁.unique h₂

end JainFirst.Unconditional.MovingEndCoverage
