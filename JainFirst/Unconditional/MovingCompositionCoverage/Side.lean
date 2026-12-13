module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Moving
public import JainFirst.Validation.CompositionRestoredRows

/-! Undo the actual planar shear at one boundary point of an augmented composition frame. Apply the fixed-brane converse to that very fibre. -/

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

local instance movingCoverageSideBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingCoverageSideJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Pt →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable {rW : ℝ} {hrW : 0 < rW} (W : NativeCylindricalTestWindow hrW)

theorem composition_side_iff (B : BraneData Model Target) {Kb : Set Target} {K' : Set Base}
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
    (hrr : r ≤ A.radius) (hread : A.readout = augmentedReadout W baseReadout)
    {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData Model Target}
    {input output : C(ChordInterval, Target)} {centre : C(Sq, Target)}
    (Ws : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {z : Pt} (hz : z ∈ Floer.closedStrip) {τ : ℝ} (hτ : (stripMap Ws.features z).2.2.1 = τ)
    (hK' : (stripMap Ws.features z).2.2.2 ∈ K')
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
    refine H f (stripMap Ws.features z).2.2.2 Q hK' ?_ ?_ ?_ ?_ hcentre hdim ?_ v hv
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
        (stripMap Ws.features z).2.2.1 (baseReadout ((stripMap Ws.features z).2.2.2, q))) = _
      rw [hτ, planarGaugeAmbientMotion_neg_cancel]
    · intro q hq
      exact (hS _).1 (hfwd q hq.1 hq.2)
  · intro hvQ
    exact hfwd v hvQ (ball_subset_ball hrr hv)

end JainFirst.Unconditional.MovingCompositionCoverage
