module

public import JainFirst.Unconditional.MovingCompositionCoverage.Side
public import JainFirst.Unconditional.ContinuationBreakingTraces.Moving
public import JainFirst.Validation.CompositionRestoredRows
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! One trace radius on a fixed brane, using the compact family of actual frames before the shear. -/

@[expose] public noncomputable section

open Filter Function Manifold Module Matrix MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.MovingCompositionCoverage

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

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (D → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => (Clock × Feature)
local notation "Jet" => (F × (Pt →L[ℝ] F))
local notation "Matrices" => (Bool ⊕ D → M3)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance movingCoverageRadiusBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingCoverageRadiusJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Pt →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable {rW : ℝ} {hrW : 0 < rW} (W : NativeCylindricalTestWindow hrW)

theorem composition_trace_radius {A : FixedCoefficients incl F} (N : CompositionReadoutWitness W A)
    (B : BraneData Model Target) [B.model.Boundaryless] [IsManifold B.model ∞ B.carrier]
    (hB : IsSmoothEmbedding B.model Model ∞ B.embedding) (hclosed : IsClosed B.support) :
    ∃ r > (0 : ℝ), r ≤ A.radius ∧
    ∀ {form : SmoothTwoForm Model Target}
      {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set Target}
      {lowerBrane upperBrane : ChordInterval → BraneData Model Target}
      {input output : C(ChordInterval, Target)} {centre : C(Sq, Target)}
      (Ws : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      {z : Pt} (_hz : z ∈ Floer.closedStrip) {τ : ℝ} (_hτ : (stripMap Ws.features z).2.2.1 = τ)
      (Q : Submodule ℝ Fibre) (_hdim : finrank ℝ Q = finrank ℝ B.modelSpace)
      (S : Set Target) (_hS : ∀ y, y ∈ S ↔ planarGaugeMotion W (-τ) y ∈ B.support)
      (_hfwd : ∀ q, q ∈ Q → q ∈ ball (0 : Fibre) A.radius → Ws.tube.tube (z, q) ∈ S),
      ∀ v ∈ ball (0 : Fibre) r, (Ws.tube.tube (z, v) ∈ S ↔ v ∈ Q) := by
  let K' : Set Base := (fun f : F ↦ f.2.2.2) '' A.featureSet
  have hK' : IsCompact K' := A.featureSet_compact.image (by fun_prop)
  let g : Base → Ambient := fun b ↦ N.baseReadout (b, 0)
  have hg : Continuous g := N.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hs : g '' K' ⊆ range incl := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨x, hx, _⟩ := N.base_actual f hf
    exact ⟨x, hx.trans (N.zero f hf).2.symm⟩
  let Kv : Set Target := incl ⁻¹' (g '' K')
  have hKv : IsCompact Kv :=
    (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding.isInducing.isCompact_preimage'
      (hK'.image hg) hs
  have hinj : ∀ b ∈ K',
      Injective ((fderiv ℝ N.baseReadout (b, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre)) := by
    rintro _ ⟨f, hf, rfl⟩
    change Injective (fiberDerivative N.baseReadout (f.2.2.2, 0))
    rw [(N.zero f hf).1]
    obtain ⟨x, -, e, he⟩ := N.base_actual f hf
    intro a b hab
    apply e.injective
    apply (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isImmersion.mfderiv_injective
      (by simp) x
    rw [← he, ← he]
    exact hab
  obtain ⟨r, hr, hrr, H⟩ := exists_uniform_traceRadius incl
    (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding B hB N.baseReadout
    N.smooth hK' hinj (hKv.inter_right hclosed) inter_subset_right A.radius_pos
  refine ⟨r, hr, hrr, ?_⟩
  intro form K δ lower upper lowerBrane upperBrane input output centre Ws z hz τ hτ Q hdim S hS hfwd
  have hmem : (stripMap Ws.features z).2.2.2 ∈ K' :=
    ⟨_, Ws.features_mem (stripParameter z.1, chordParameter z.2), rfl⟩
  have h0 : (0 : Fibre) ∈ ball (0 : Fibre) A.radius := mem_ball_self A.radius_pos
  refine composition_side_iff W B H hrr N.readout_eq Ws hz hτ hmem Q hdim S hS hfwd
    ⟨?_, (hS _).1 (hfwd 0 Q.zero_mem h0)⟩
  refine ⟨_, hmem, ?_⟩
  symm
  rw [← planarGaugeAmbientMotion_inclusion, fibre_readout Ws hz h0, N.readout_eq]
  change planarGaugeAmbientMotion W (-τ) (planarGaugeAmbientMotion W
    (stripMap Ws.features z).2.2.1 (N.baseReadout ((stripMap Ws.features z).2.2.2, 0))) = _
  rw [hτ, planarGaugeAmbientMotion_neg_cancel]

end JainFirst.Unconditional.MovingCompositionCoverage
