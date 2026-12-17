module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.SphereProduct
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# The true finite-feature coefficients of the actual mixed-stage tube

The genuine derivative and Gram left inverse read physical tangents.
The ambient complex structure and the actual skew height field give the
principal part and displacement residual of the native section.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1930000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "M" => (Features × Fibre)
local notation "N" => (Jets × Fibre)
local notation "domain" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u
local notation "T" => mixedStageCompatibleCoreSpatialAmbient G φ axes u

/-- The genuine horizontal derivative of the physical ambient tube. -/
def mixedStageCompatibleCoreSpatialHorizontal (q : M) : Features →L[ℝ] Ambient :=
  (fderiv ℝ T q).comp (ContinuousLinearMap.inl ℝ Features Fibre)

theorem contDiff_mixedStageCompatibleCoreSpatialHorizontal :
    ContDiff ℝ ∞ (mixedStageCompatibleCoreSpatialHorizontal G φ axes u) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u)).2.clm_comp
    contDiff_const

theorem contDiff_mixedStageCompatibleCoreSpatialVertical :
    ContDiff ℝ ∞ (fiberDerivative T) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u)).2.clm_comp
    contDiff_const

/-- The actual ambient Gram inverse of the vertical chart derivative. -/
def mixedStageCompatibleCoreSpatialRead (q : M) : Ambient →L[ℝ] Fibre :=
  spatialGramLeftInverse (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E)) (fiberDerivative T q)

theorem mixedStageCompatibleCoreSpatialRead_apply (q : M) (hq : q ∈ domain) (v : Fibre) :
    mixedStageCompatibleCoreSpatialRead G φ axes u q (fiberDerivative T q v) = v :=
  spatialGramLeftInverse_apply _ _ _ hq.1 _

theorem contDiffOn_mixedStageCompatibleCoreSpatialRead :
    ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialRead G φ axes u) domain :=
  (contDiffOn_spatialGramLeftInverse (n := ⊤) (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E))).comp
      (contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes u).contDiffOn (fun _ h ↦ h.1)

/-- The actual (J) read at the tube point in the physical coordinates. -/
def mixedStageCompatibleCoreSpatialComplex
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (q : M) : Ambient →L[ℝ] Ambient := by
  exact roundSpatialAmbientStructure (Dart E) J (q.1.1, mixedStageCompatibleCoreSpatialAmbient G φ axes u q)

variable (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
  (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)

theorem contDiffOn_mixedStageCompatibleCoreSpatialComplex :
    ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialComplex G φ axes u J) domain := by
  apply (contDiffOn_roundSpatialAmbientStructure D J).comp
    (((contDiff_fst.comp contDiff_fst).prodMk (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u)).contDiffOn)
  exact fun _ h ↦ ⟨mem_univ _, h.2⟩

/-- The exact principal coefficient on the complete finite jet feature space. -/
def mixedStageCompatibleCoreSpatialPrincipal (q : N) : Fibre →L[ℝ] Fibre :=
  let a := roundGraphSpatialPrimary q
  (mixedStageCompatibleCoreSpatialRead G φ axes u a).comp
    ((mixedStageCompatibleCoreSpatialComplex G φ axes u J a).comp (fiberDerivative T a))

/-- The exact displacement residual, holding the chart coordinate fixed in
the two physical derivatives. -/
def mixedStageCompatibleCoreSpatialZerothResidual (q : N) : Fibre :=
  let a := roundGraphSpatialPrimary q
  let H := mixedStageCompatibleCoreSpatialHorizontal G φ axes u a
  let v := spatialAmbientHeightField D (axes) (T a)
  mixedStageCompatibleCoreSpatialRead G φ axes u a
    (H q.1.2.1 + mixedStageCompatibleCoreSpatialComplex G φ axes u J a (H q.1.2.2 - v))

theorem contDiffOn_mixedStageCompatibleCoreSpatialPrincipal :
    ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialPrincipal G φ axes u J)
      (roundGraphSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set N := roundGraphSpatialPrimary (E := E) ⁻¹' domain
  have hP : ContDiffOn ℝ ∞ (roundGraphSpatialPrimary (E := E)) U :=
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).contDiffOn
  have hM : MapsTo (roundGraphSpatialPrimary (E := E)) U domain := fun _ h ↦ h
  have hread := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).comp hP hM
  have hj := (contDiffOn_mixedStageCompatibleCoreSpatialComplex G φ axes u J).comp hP hM
  have hv := (contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes u).comp_contDiffOn hP
  exact hread.clm_comp (hj.clm_comp hv)

theorem contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual :
    ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialZerothResidual G φ axes u J)
      (roundGraphSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set N := roundGraphSpatialPrimary (E := E) ⁻¹' domain
  have hP : ContDiffOn ℝ ∞ (roundGraphSpatialPrimary (E := E)) U :=
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).contDiffOn
  have hM : MapsTo (roundGraphSpatialPrimary (E := E)) U domain := fun _ h ↦ h
  have hread := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).comp hP hM
  have hj := (contDiffOn_mixedStageCompatibleCoreSpatialComplex G φ axes u J).comp hP hM
  have hd := (contDiff_mixedStageCompatibleCoreSpatialHorizontal G φ axes u).comp_contDiffOn hP
  have hs : ContDiffOn ℝ ∞ (fun q : N ↦ q.1.2.1) U := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : N ↦ q.1.2.2) U := by fun_prop
  have hv := ((spatialAmbientHeightField D (axes)).contDiff.comp
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).comp (contDiff_roundGraphSpatialPrimary (E := E)))).contDiffOn (s := U)
  exact hread.clm_apply ((hd.clm_apply hs).add (hj.clm_apply ((hd.clm_apply ht).sub hv)))

end JainFirst.Pairwise
