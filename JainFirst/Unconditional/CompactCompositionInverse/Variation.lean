module

public import JainFirst.Unconditional.CompactCompositionInverse.CompactExterior
public import JainFirst.Unconditional.CompactCompositionInverse.Parameter

import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Recover both physical zeroth coefficients from the same background and take the uniform limit of their derivatives. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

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

local instance compactVariationFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactVariationDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactVariationDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactVariationJetProper : ProperSpace Jet := by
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

variable {R : RoundTrip E} {p : R.Matched} {δ : ℝ} (W : Family p δ)

def baseline (R : RoundTrip E) (T : ℝ) :=
  (selectedCompactRoundTrip R.forward R.reverse R.bf R.br).data T

theorem clock_zero (R : RoundTrip E) (T : ℝ) (hT : 4 ≤ T) (z : Point) :
    AgreesAt (equation R (clockParameter R 0)) (baseline R T)
      (coefficientLength T z.1,z.2) z := by
  have he : equation R (clockParameter R 0) = baseline R 4 := by
    change relativeData R.forward.family _ 4 ((0/relativeScale 4) • R.c) = _
    rw [zero_div,zero_smul,relativeData_parameter_zero]
    rfl
  rw [he]
  exact fixed_length_base R hT z.1 z.2

def windowTime (x : Feature) : Point := (x.1.1,x.2.1)

theorem feature_time (T : ℝ) (z : Point) (hz : z ∈ S₀) :
    windowTime (stripMap (restored W T).features z) =
      (coefficientLength (neck W T) z.1,z.2) := by
  let L := W.atLength (neck W T) (le_max_left _ _)
  change windowTime (stripMap L.sectionAt.features z) = _
  rw [L.features_eq]
  have h₁ := congrArg Prod.fst (congrFun L.clock_eq z)
  have h₂ := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  exact Prod.ext h₁ h₂

theorem variation_limit : ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ Floer.openStrip,
    ‖fderiv ℝ ((restored W T).tube.continuationZerothResidualInFrame (R.datum (neck W T)) z) 0 -
      fderiv ℝ ((restored W T).tube.continuationZerothResidualInFrame (baseline R (neck W T)) z) 0‖
        ≤ ε := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let A := W.coefficients
  let q := A.readout
  have hq : ContDiff ℝ ∞ q := A.readout_smooth
  have hclock : ContDiff ℝ ∞ (windowTime (E := E)) := contDiff_fst.fst.prodMk contDiff_snd.fst
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ := (J).exists_contMDiffOn_retraction isOpen_univ
    (subset_univ _)
  let H := parameterZeroth q windowTime (parameterAmbientStructure J ρ (equation R))
    (parameterAmbientHamiltonian J ρ (equation R))
  have hJ := contDiffOn_parameterAmbientStructure J ρ (equation R) hOa (J).contMDiff hρ
    (selectedCompactRelativeData_jointSmooth_structure R.forward R.reverse R.bf R.br)
  have hXH := contDiffOn_parameterAmbientHamiltonian J ρ (equation R)
    (sphereProductForm_isSymplectic D).isNondegenerate (J).contMDiff hρ
    (selectedCompactRelativeData_jointSmooth_hamiltonian R.forward R.reverse R.bf R.br)
  have hH := (contDiffOn_parameterCoefficients q windowTime hq hclock hJ hXH).2
  have hHa (a : ℝ × HilbertParameters) (b : Jet) (hb : b ∈ A.backgroundSet) :
      ContDiffAt ℝ ∞ H (a,b,0) := by
    rw [A.backgroundSet_eq] at hb
    have hu : (b, (0 : Fibre)) ∈ domain q Oa := by
      refine ⟨A.readout_injective b.1 hb.1,?_⟩
      change A.readout (b.1,0) ∈ Oa
      obtain ⟨x,hx,_⟩ := A.featureSet_actual b.1 hb.1
      rw [W.frameFeature_eq] at hx
      rw [(W.readout_centre b.1 hb.1).1,← hx]
      exact hiO (mem_range_self x)
    exact hH.contDiffAt ((isOpen_univ.prod (isOpen_domain q hq hOa)).mem_nhds
      (show (a,b,(0 : Fibre)) ∈ univ ×ˢ domain q Oa from ⟨mem_univ _,hu⟩))
  have hP : Continuous (clockParameter R) :=
    continuous_const.prodMk ((continuous_id.div_const _).smul continuous_const)
  have ht : Tendsto (fun T ↦ relativeScale (neck W T)) atTop (𝓝 0) :=
    tendsto_relativeScale_zero.comp (tendsto_atTop_mono
      (fun T ↦ show T ≤ neck W T from le_max_right _ _) tendsto_id)
  intro ε hε
  filter_upwards [vertical_limit A.backgroundSet_compact H _ hP hHa ht ε hε] with T hT
  intro z hz
  let L := restored W T
  have hc : z ∈ S₀ := Ioo_subset_Icc_self hz
  let χ := stripMap L.features
  have hr (w : Point) (hw : w ∈ S₀) (x : Fibre) (hx : x ∈ ball (0 : Fibre) L.tube.radius) :
      q (χ w,x) = J (L.tube.tube (w,x)) := L.readout_tube w hw x (by rwa [← L.tube_radius])
  have read (k : ℝ) (K : ContinuationData (sphereProductForm (Dart E)))
      (h : ∀ w : Point, AgreesAt (equation R (clockParameter R k)) K
        (coefficientLength (neck W T) w.1,w.2) w) :
      fderiv ℝ (L.tube.continuationZerothResidualInFrame K z) 0 =
        fderiv ℝ (fun x ↦ H (clockParameter R k,L.background z,x)) 0 := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [ball_mem_nhds (0 : Fibre) L.tube.radius_pos] with x hx
    have hI : Injective (vertical q (χ z,x)) :=
      A.readout_injective_ball _ (L.features_mem _) x (by rwa [← L.tube_radius])
    rw [L.background_eq z hc]
    exact (exact_window_readout q windowTime L.tube J ρ hOa (J).contMDiff hρ
      (fun y _ ↦ hiO (mem_range_self y)) hleft (equation R) χ L.features_smooth hq K
      (coefficientLength (neck W T)) (feature_time W T) hr (clockParameter R k)
      (fun w y ↦ ⟨(h w).1 y,(h w).2 y⟩) hz hx hI).2.symm
  have hN : 4 ≤ neck W T := W.start_ge.trans (le_max_left _ _)
  rw [read _ _ (fun w ↦ exact_coefficients R hN w.1 w.2),read _ _ (clock_zero R _ hN)]
  exact hT _ (L.background_mem z)

end JainFirst.Unconditional.CompactCompositionInverse
