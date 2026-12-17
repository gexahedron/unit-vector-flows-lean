module
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.MovingEndInverse.ParameterAE
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! A compactly supported parameter derivative in the original frame, on any regular chart. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndObservationFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactEndObservationDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndObservationDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndObservationJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => domain (sideOf e) T
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripWeightLogDerivative)


open JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Native.Slice.Block

local notation "L₀" => StripLp (E := Fibre) 4

variable {planes planes' : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (U : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ planes)

structure Observation (R : RoundTrip E) (t : ℝ) (b : StripW1p δ planes 4) (f : ℝ → L₀) : Prop where
  smooth : DifferentiableAt ℝ f 0
  read : ∀ᶠ σ in 𝓝 (0 : ℝ), (f σ : Point → Fibre) =ᵐ[ν] fun z ↦
    Real.exp (δ * |z.1|) • U.frame b z (continuationNativeResidual (R.datum (t+σ)) (U.map b) z)

variable {U} {t : ℝ} {b : StripW1p δ planes 4} {f : ℝ → StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4}

theorem Observation.support (F : Observation U R t b f) (k : ℝ) :
    ∀ᵐ z ∂ν, |t|+2 < |z.1| → (fderiv ℝ f 0 k) z = 0 := by
  let m := fun _ : Point ↦ (0 : Fibre →L[ℝ] Fibre)
  refine parameter_derivative_ae f f F.smooth F.smooth m {z : Point | |t|+2 < |z.1|} ?_ k
  have hn : ∀ᶠ σ in 𝓝 (0:ℝ), t+σ ∈ Ioo (t-1) (t+1) :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show t + (0:ℝ) ∈ Ioo (t-1) (t+1) from ⟨by linarith, by linarith⟩))
  filter_upwards [F.read,hn] with σ hs ht
  filter_upwards [hs,F.read.self_of_nhds] with z hs₁ h₀ he
  have hz : z.1 ∈ sourceTails (|t| + 2) := by
    rcases lt_abs.mp (show |t|+2 < |z.1| from he) with h|h
    · exact Or.inr h.le
    · exact Or.inl (show z.1 ≤ -(|t|+2) by linarith)
  have hc (r : ℝ) (hr : t+r ∈ Ioo (t-1) (t+1)) :
      continuationNativeResidual (R.datum (t+r)) (U.map b) z =
      continuationNativeResidual (ContinuationData.ofStripData R.base) (U.map b) z :=
    compact_residual_local_tails R.forward R.reverse R.bf R.br t hr R.c _ _ hz
  rw [hs₁,h₀,hc σ ht,hc 0 hn.self_of_nhds,sub_self]
  rfl

theorem Observation.transfer
    {V : SpatialStripTube Iₛ (M := Target) δ planes'}
    {u : StripW1p δ planes' 4} {g : ℝ → L₀}
    (F : Observation U R t b f) (G : Observation V R t u g) (m : Point → Fibre →L[ℝ] Fibre)
    (he : ∀ z ∈ openStrip, |z.1| ≤ |t|+2 →
      stripMap (U.map b) =ᶠ[𝓝 z] stripMap (V.map u))
    (hm : ∀ z ∈ openStrip, |z.1| ≤ |t|+2 → ∀ v : Fibre, (U.frame b z : Fibre ≃L[ℝ] Fibre) v =
      m z ((V.frame u z : Fibre ≃L[ℝ] Fibre) v)) (k : ℝ) :
    ∀ᵐ z ∂ν, fderiv ℝ f 0 k z = m z (fderiv ℝ g 0 k z) := by
  have h : ∀ᵐ z ∂ν, z ∈ {z : Point | |z.1| ≤ |t|+2} →
      fderiv ℝ f 0 k z = m z (fderiv ℝ g 0 k z) := by
    refine parameter_derivative_ae f g F.smooth G.smooth m _ ?_ k
    filter_upwards [F.read,G.read] with σ hs ht
    filter_upwards [hs,ht,F.read.self_of_nhds,G.read.self_of_nhds,ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hf hg hf₀ hg₀ hz hp
    have hc (r : ℝ) := continuationNativeResidual_eq_of_germ (R.datum (t+r)) _ _ (he z hz hp)
    rw [hf,hg,hf₀,hg₀,map_sub,map_smul,map_smul,hm z hz hp,hm z hz hp,hc σ,hc 0]
  filter_upwards [h,F.support k,G.support k] with z hz hf hg
  rcases le_or_gt |z.1| (|t|+2) with hl | hl
  · exact hz hl
  · rw [hf hl,hg hl,map_zero]

end JainFirst.Unconditional.CompactEndInverse
