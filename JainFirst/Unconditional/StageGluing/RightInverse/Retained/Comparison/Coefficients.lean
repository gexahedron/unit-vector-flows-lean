module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Shift
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceLinearSymbol
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-!
# Package B, part 3: exact conjugation of the coefficient symbols on a shifted region

* `mem_coefficientDomain_of_tube`: every point of a spatial tube with the canonical compact tube of a
  core lies in the open coefficient domain of that core (mixed-stage form of
  `roundGraphSpatialCoefficientDomain_mem_of_tube`).
* `CompletedPhysicalSection` coefficients: the finite principal and zeroth-residual coefficients at
  the retained background are the geometric pair coefficients of the retained tube
  (`completedSection_coefficients_eq_pair`), so the section coefficient is the pair-coefficient
  symbol almost everywhere (`sectionCoefficient_ae_eq_pair`).
* `coefficient_conj_ae`: on an open subregion of a shifted region, the coefficient symbol of a
  coefficient section of the shifted core, composed with the inverse alignment in the three jet
  slots, is the inverse alignment of the translated section coefficient of the model, almost
  everywhere. This is the exact covariance (no defect) of the plan's B1–B4, obtained from
  `spatialCentreJet_conjugates_on_exterior` and the tube germ of `ShiftedOn.tube_eventuallyEq`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every point of a spatial tube with the canonical compact tube lies in the coefficient domain. -/
theorem mem_coefficientDomain_of_tube {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (m.straightened a))
    {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ a m T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a m T)
    (w : ℝ × ℝ) (x : Dart E → EuclideanSpace ℝ (Fin 2)) (hx : x ∈ ball 0 S.radius) :
    (mixedStageCompatibleCoreSpatialFeatureMap G a m T w, x) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ a m := by
  let y := S.tube (w, x)
  let e : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    S.tube_frame w x hx
  let L : (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Vec3) :=
    mfderiv (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → Vec3) (sphereProductInclusion (Dart E)) y
  have hL (v : Dart E → EuclideanSpace ℝ (Fin 2)) : ‖L v‖ = ‖v‖ :=
    norm_mvfderiv_sphereProductInclusion (Dart E) y v
  have hi := (AddMonoidHomClass.isometry_of_norm L hL).injective.comp e.symm.injective
  refine ⟨?_, ?_⟩
  · intro p q hpq
    apply hi
    exact (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ a m T S hTube w x hx p).symm.trans
      (hpq.trans (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ a m T S hTube w x hx q))
  · rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ a m T S hTube]
    exact sphereProductInclusion_mem_ambientOpen (Dart E) y

/-- **Coefficients of a completed physical section are the pair coefficients of its tube.** -/
theorem completedSection_coefficients_eq_pair {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ a u δ)
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius,
      mixedStageCompatibleCoreSpatialPrincipal G φ a (MixedStageCompatibleCoreMap.ofStrip G u)
          A.complexStructure (C.background z, x) = C.tube.pairPrincipalInFrame A z x ∧
        mixedStageCompatibleCoreSpatialZerothResidual G φ a (MixedStageCompatibleCoreMap.ofStrip G u)
          A.complexStructure (C.background z, x) = C.tube.pairZerothResidualInFrame A z x := by
  intro z hz x hx
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hHeight := mixedStageCompatibleCore_chordVectorField a hH
  have hd := mem_coefficientDomain_of_tube G φ a (MixedStageCompatibleCoreMap.ofStrip G u) C.frame
    C.tube C.compactTube_eq z x hx
  rw [C.background_eq z hzC]
  exact ⟨mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ a
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame C.tube C.compactTube_eq A z hzC x hx hd,
    mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ a
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame C.tube C.compactTube_eq A hHeight z hz x hx
      hd⟩

/-- The section coefficient is the pair-coefficient symbol of the retained tube. -/
theorem sectionCoefficient_ae_eq_pair {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ a u δ)
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) ×
        (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)),
      sectionCoefficient C z j = j.2.1 + C.tube.pairPrincipalInFrame A z 0 j.2.2 +
        fderiv ℝ (C.tube.pairZerothResidualInFrame A z) 0 j.1 :=
  C.tube.spatialCentreJetCoefficient_ae_eq_actual A C.background C.domain_open _ _
    C.principal_smooth C.residual_smooth C.background_mem
    (completedSection_coefficients_eq_pair C hH)

/-- The coefficient symbol of a coefficient section is its pair-coefficient symbol. -/
theorem coefficientSection_ae_eq_pair {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {stage : Finset E} {m : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {A : StripData (sphereProductForm (Dart E))}
    {δ : ℝ} (CS : CoefficientSection G φ a m T A δ) :
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) ×
        (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)),
      CS.tube.spatialCentreJetCoefficient CS.background CS.domain CS.domain_open
          (mixedStageCompatibleCoreSpatialPrincipal G φ a m A.complexStructure)
          (mixedStageCompatibleCoreSpatialZerothResidual G φ a m A.complexStructure)
          CS.principal_smooth CS.residual_smooth z j =
        j.2.1 + CS.tube.pairPrincipalInFrame A z 0 j.2.2 +
          fderiv ℝ (CS.tube.pairZerothResidualInFrame A z) 0 j.1 :=
  CS.tube.spatialCentreJetCoefficient_ae_eq_actual A CS.background CS.domain_open _ _
    CS.principal_smooth CS.residual_smooth CS.background_mem CS.coefficients

/-- The pair zeroth residual of a completed physical section is differentiable at the centre. -/
theorem completedSection_pairZeroth_differentiableAt {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ a u δ)
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    {w : ℝ × ℝ} (hw : w ∈ Floer.openStrip) :
    DifferentiableAt ℝ (C.tube.pairZerothResidualInFrame A w) 0 := by
  let F := mixedStageCompatibleCoreSpatialZerothResidual G φ a
    (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure
  have hO : IsOpen (C.domain ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius) :=
    C.domain_open.prod isOpen_ball
  have hbg : C.background w ∈ C.domain := C.background_mem (subset_closure (mem_range_self w))
  have hmem : (C.background w, (0 : Dart E → EuclideanSpace ℝ (Fin 2))) ∈
      C.domain ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius :=
    ⟨hbg, mem_ball_self C.tube.radius_pos⟩
  have hF : DifferentiableAt ℝ F (C.background w, 0) :=
    ((C.residual_smooth _ hmem).contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hag : DifferentiableAt ℝ
      (fun x : Dart E → EuclideanSpace ℝ (Fin 2) ↦ (C.background w, x)) 0 :=
    ((hasFDerivAt_const (C.background w) 0).prodMk (hasFDerivAt_id 0)).differentiableAt
  have hD : DifferentiableAt ℝ (fun x : Dart E → EuclideanSpace ℝ (Fin 2) ↦
      F (C.background w, x)) 0 := hF.comp 0 hag
  have hEq : (fun x : Dart E → EuclideanSpace ℝ (Fin 2) ↦ F (C.background w, x)) =ᶠ[𝓝 0]
      C.tube.pairZerothResidualInFrame A w :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self C.tube.radius_pos))
      (fun x hx ↦ (completedSection_coefficients_eq_pair C hH w hw x hx).2)
  exact hD.congr_of_eventuallyEq hEq.symm

/-- **Exact conjugation on a shifted region.** The coefficient symbol of a coefficient section of
the shifted core, applied to the inverse alignment of a jet, is the inverse alignment of the
translated section coefficient of the model, at almost every point over an open subregion. -/
theorem coefficient_conj_ae {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    {m : MixedStageCompatibleCoreMap G stage} {T : StripProductTransport (m.straightened a)}
    {δ : ℝ} (CS : CoefficientSection G φ a m T A δ)
    {i o : mixedStageChord G A stage} {u : Strip A i o} (C : CompletedPhysicalSection G φ a u δ)
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ShiftedOn T C.frame Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {Ω' : Set ℝ} (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω) :
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), z.1 ∈ Ω' →
      ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
          (Dart E → EuclideanSpace ℝ (Fin 2)),
        CS.tube.spatialCentreJetCoefficient CS.background CS.domain CS.domain_open
            (mixedStageCompatibleCoreSpatialPrincipal G φ a m A.complexStructure)
            (mixedStageCompatibleCoreSpatialZerothResidual G φ a m A.complexStructure)
            CS.principal_smooth CS.residual_smooth z
            ((h.align s₀).symm j.1, (h.align s₀).symm j.2.1, (h.align s₀).symm j.2.2) =
          (h.align s₀).symm (sectionCoefficient C (z + (c, 0)) j) := by
  have hSec := (measurePreserving_nativeStripShift c).quasiMeasurePreserving.tendsto_ae.eventually
    (sectionCoefficient_ae_eq_pair C hH)
  filter_upwards [coefficientSection_ae_eq_pair CS, hSec, Floer.openStrip_ae] with z hA hS hz hzΩ j
  have hzc : z + (c, 0) ∈ Floer.openStrip := by
    change (z + (c, 0)).2 ∈ Ioo (0 : ℝ) 1
    rw [Prod.snd_add, add_zero]
    exact hz
  have hEq := h.tube_eventuallyEq φ hs₀ hΩ' hsub CS.tube C.tube CS.compactTube_eq C.compactTube_eq
    hzΩ 0
  have hf := completedSection_pairZeroth_differentiableAt C hH hzc
  have hconj := C.tube.spatialCentreJet_conjugates_on_exterior CS.tube A (h.align s₀) c hz hf hEq j
  rw [hA, hS j]
  exact hconj

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
