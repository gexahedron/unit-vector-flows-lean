module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.SphereProduct

/-!
# The true finite-feature coefficients of the spatial graph tube

An ordinary vertical derivative and its Gram left inverse read the physical
tangent. The ambient extension of the actual complex structure and the
skew height field give the genuine principal and displacement residual.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1930000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "M" => (Features × Fibre)
local notation "N" => (Jets × Fibre)
local notation "domain" => roundGraphSpatialCoefficientDomain G φ u
local notation "T" => roundGraphSpatialAmbient G φ u

/-- The genuine horizontal derivative of the physical ambient tube. -/
def roundGraphSpatialHorizontal (q : M) : Features →L[ℝ] Ambient :=
  (fderiv ℝ T q).comp (ContinuousLinearMap.inl ℝ Features Fibre)

theorem contDiff_roundGraphSpatialHorizontal :
    ContDiff ℝ ∞ (roundGraphSpatialHorizontal G φ u) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_roundGraphSpatialAmbient G φ u)).2.clm_comp
    contDiff_const

theorem contDiff_roundGraphSpatialVertical :
    ContDiff ℝ ∞ (fiberDerivative T) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_roundGraphSpatialAmbient G φ u)).2.clm_comp
    contDiff_const

/-- The actual ambient Gram inverse of the vertical chart derivative. -/
def roundGraphSpatialRead (q : M) : Ambient →L[ℝ] Fibre :=
  spatialGramLeftInverse (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E)) (fiberDerivative T q)

theorem roundGraphSpatialRead_apply (q : M) (hq : q ∈ domain) (v : Fibre) :
    roundGraphSpatialRead G φ u q (fiberDerivative T q v) = v :=
  spatialGramLeftInverse_apply _ _ _ hq.1 _

theorem contDiffOn_roundGraphSpatialRead :
    ContDiffOn ℝ ∞ (roundGraphSpatialRead G φ u) domain :=
  (contDiffOn_spatialGramLeftInverse (n := ⊤) (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E))).comp
      (contDiff_roundGraphSpatialVertical G φ u).contDiffOn (fun _ h ↦ h.1)

/-- The actual (J) read at the tube point in the physical coordinates. -/
def roundGraphSpatialComplex
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (q : M) : Ambient →L[ℝ] Ambient := by
  exact roundSpatialAmbientStructure (Dart E) J (q.1.1, roundGraphSpatialAmbient G φ u q)

variable (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
  (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)

theorem contDiffOn_roundGraphSpatialComplex :
    ContDiffOn ℝ ∞ (roundGraphSpatialComplex G φ u J) domain := by
  apply (contDiffOn_roundSpatialAmbientStructure D J).comp
    (((contDiff_fst.comp contDiff_fst).prodMk (contDiff_roundGraphSpatialAmbient G φ u)).contDiffOn)
  exact fun _ h ↦ ⟨mem_univ _, h.2⟩

/-- Discard derivative features when evaluating the chart itself. -/
@[expose] def roundGraphSpatialPrimary (q : N) : M := (q.1.1, q.2)

theorem contDiff_roundGraphSpatialPrimary {n : ℕ∞ω} :
    ContDiff ℝ n (roundGraphSpatialPrimary (E := E)) :=
  (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd

/-- The exact principal coefficient on the complete finite jet feature space. -/
def roundGraphSpatialPrincipal (q : N) : Fibre →L[ℝ] Fibre :=
  let a := roundGraphSpatialPrimary q
  (roundGraphSpatialRead G φ u a).comp
    ((roundGraphSpatialComplex G φ u J a).comp (fiberDerivative T a))

/-- The exact displacement residual, holding the chart coordinate fixed in
the two physical derivatives. -/
def roundGraphSpatialZerothResidual (q : N) : Fibre :=
  let a := roundGraphSpatialPrimary q
  let H := roundGraphSpatialHorizontal G φ u a
  let v := spatialAmbientHeightField D (roundGraphHeightAxes G φ X Y) (T a)
  roundGraphSpatialRead G φ u a
    (H q.1.2.1 + roundGraphSpatialComplex G φ u J a (H q.1.2.2 - v))

theorem contDiffOn_roundGraphSpatialPrincipal :
    ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ u J)
      (roundGraphSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set N := roundGraphSpatialPrimary (E := E) ⁻¹' domain
  have hP : ContDiffOn ℝ ∞ (roundGraphSpatialPrimary (E := E)) U :=
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).contDiffOn
  have hM : MapsTo (roundGraphSpatialPrimary (E := E)) U domain := fun _ h ↦ h
  have hread := (contDiffOn_roundGraphSpatialRead G φ u).comp hP hM
  have hj := (contDiffOn_roundGraphSpatialComplex G φ u J).comp hP hM
  have hv := (contDiff_roundGraphSpatialVertical G φ u).comp_contDiffOn hP
  exact hread.clm_comp (hj.clm_comp hv)

theorem contDiffOn_roundGraphSpatialZerothResidual :
    ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u J)
      (roundGraphSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set N := roundGraphSpatialPrimary (E := E) ⁻¹' domain
  have hP : ContDiffOn ℝ ∞ (roundGraphSpatialPrimary (E := E)) U :=
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).contDiffOn
  have hM : MapsTo (roundGraphSpatialPrimary (E := E)) U domain := fun _ h ↦ h
  have hread := (contDiffOn_roundGraphSpatialRead G φ u).comp hP hM
  have hj := (contDiffOn_roundGraphSpatialComplex G φ u J).comp hP hM
  have hd := (contDiff_roundGraphSpatialHorizontal G φ u).comp_contDiffOn hP
  have hs : ContDiffOn ℝ ∞ (fun q : N ↦ q.1.2.1) U := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : N ↦ q.1.2.2) U := by fun_prop
  have hv := ((spatialAmbientHeightField D (roundGraphHeightAxes G φ X Y)).contDiff.comp
    ((contDiff_roundGraphSpatialAmbient G φ u).comp (contDiff_roundGraphSpatialPrimary (E := E)))).contDiffOn (s := U)
  exact hread.clm_apply ((hd.clm_apply hs).add (hj.clm_apply ((hd.clm_apply ht).sub hv)))

end JainFirst.Floer.V4
