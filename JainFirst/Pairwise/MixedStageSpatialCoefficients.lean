module

public import JainFirst.Pairwise.MixedStageSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Pairwise.MixedStageSpatialCoefficientDomain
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
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "M" => (Features × Fibre)
local notation "N" => (Jets × Fibre)
local notation "domain" => mixedStageSpatialCoefficientDomain G φ axes u
local notation "T" => mixedStageSpatialAmbient G φ axes u

/-- The genuine horizontal derivative of the physical ambient tube. -/
def mixedStageSpatialHorizontal (q : M) : Features →L[ℝ] Ambient :=
  (fderiv ℝ T q).comp (ContinuousLinearMap.inl ℝ Features Fibre)

theorem contDiff_mixedStageSpatialHorizontal :
    ContDiff ℝ ∞ (mixedStageSpatialHorizontal G φ axes u) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_mixedStageSpatialAmbient G φ axes u)).2.clm_comp
    contDiff_const

theorem contDiff_mixedStageSpatialVertical :
    ContDiff ℝ ∞ (fiberDerivative T) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_mixedStageSpatialAmbient G φ axes u)).2.clm_comp
    contDiff_const

/-- The actual ambient Gram inverse of the vertical chart derivative. -/
def mixedStageSpatialRead (q : M) : Ambient →L[ℝ] Fibre :=
  spatialGramLeftInverse (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E)) (fiberDerivative T q)

theorem mixedStageSpatialRead_apply (q : M) (hq : q ∈ domain) (v : Fibre) :
    mixedStageSpatialRead G φ axes u q (fiberDerivative T q v) = v :=
  spatialGramLeftInverse_apply _ _ _ hq.1 _

theorem contDiffOn_mixedStageSpatialRead :
    ContDiffOn ℝ ∞ (mixedStageSpatialRead G φ axes u) domain :=
  (contDiffOn_spatialGramLeftInverse (n := ⊤) (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E))).comp
      (contDiff_mixedStageSpatialVertical G φ axes u).contDiffOn (fun _ h ↦ h.1)

/-- The actual (J) read at the tube point in the physical coordinates. -/
def mixedStageSpatialComplex
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (q : M) : Ambient →L[ℝ] Ambient := by
  exact roundSpatialAmbientStructure (Dart E) J (q.1.1, mixedStageSpatialAmbient G φ axes u q)

variable (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
  (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)

theorem contDiffOn_mixedStageSpatialComplex :
    ContDiffOn ℝ ∞ (mixedStageSpatialComplex G φ axes u J) domain := by
  apply (contDiffOn_roundSpatialAmbientStructure D J).comp
    (((contDiff_fst.comp contDiff_fst).prodMk (contDiff_mixedStageSpatialAmbient G φ axes u)).contDiffOn)
  exact fun _ h ↦ ⟨mem_univ _, h.2⟩

/-- The exact principal coefficient on the complete finite jet feature space. -/
def mixedStageSpatialPrincipal (q : N) : Fibre →L[ℝ] Fibre :=
  let a := roundGraphSpatialPrimary q
  (mixedStageSpatialRead G φ axes u a).comp
    ((mixedStageSpatialComplex G φ axes u J a).comp (fiberDerivative T a))

/-- The exact displacement residual, holding the chart coordinate fixed in
the two physical derivatives. -/
def mixedStageSpatialZerothResidual (q : N) : Fibre :=
  let a := roundGraphSpatialPrimary q
  let H := mixedStageSpatialHorizontal G φ axes u a
  let v := spatialAmbientHeightField D (axes) (T a)
  mixedStageSpatialRead G φ axes u a
    (H q.1.2.1 + mixedStageSpatialComplex G φ axes u J a (H q.1.2.2 - v))

theorem contDiffOn_mixedStageSpatialPrincipal :
    ContDiffOn ℝ ∞ (mixedStageSpatialPrincipal G φ axes u J)
      (roundGraphSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set N := roundGraphSpatialPrimary (E := E) ⁻¹' domain
  have hP : ContDiffOn ℝ ∞ (roundGraphSpatialPrimary (E := E)) U :=
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).contDiffOn
  have hM : MapsTo (roundGraphSpatialPrimary (E := E)) U domain := fun _ h ↦ h
  have hread := (contDiffOn_mixedStageSpatialRead G φ axes u).comp hP hM
  have hj := (contDiffOn_mixedStageSpatialComplex G φ axes u J).comp hP hM
  have hv := (contDiff_mixedStageSpatialVertical G φ axes u).comp_contDiffOn hP
  exact hread.clm_comp (hj.clm_comp hv)

theorem contDiffOn_mixedStageSpatialZerothResidual :
    ContDiffOn ℝ ∞ (mixedStageSpatialZerothResidual G φ axes u J)
      (roundGraphSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set N := roundGraphSpatialPrimary (E := E) ⁻¹' domain
  have hP : ContDiffOn ℝ ∞ (roundGraphSpatialPrimary (E := E)) U :=
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).contDiffOn
  have hM : MapsTo (roundGraphSpatialPrimary (E := E)) U domain := fun _ h ↦ h
  have hread := (contDiffOn_mixedStageSpatialRead G φ axes u).comp hP hM
  have hj := (contDiffOn_mixedStageSpatialComplex G φ axes u J).comp hP hM
  have hd := (contDiff_mixedStageSpatialHorizontal G φ axes u).comp_contDiffOn hP
  have hs : ContDiffOn ℝ ∞ (fun q : N ↦ q.1.2.1) U := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : N ↦ q.1.2.2) U := by fun_prop
  have hv := ((spatialAmbientHeightField D (axes)).contDiff.comp
    ((contDiff_mixedStageSpatialAmbient G φ axes u).comp (contDiff_roundGraphSpatialPrimary (E := E)))).contDiffOn (s := U)
  exact hread.clm_apply ((hd.clm_apply hs).add (hj.clm_apply ((hd.clm_apply ht).sub hv)))

end JainFirst.Pairwise
