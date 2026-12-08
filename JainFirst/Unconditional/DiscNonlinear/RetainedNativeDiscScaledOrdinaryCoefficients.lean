module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficientAlgebra

/-! The actual conformal source frame rescales first physical jets and
the height field without introducing a reciprocal scale in the native
equation. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "T" => mixedStageCompatibleCoreSpatialAmbient G φ axes u
local notation "domain" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u

theorem contDiffOn_nativeDiscScaledSpatialZeroth
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    ContDiffOn ℝ ∞ (nativeDiscScaledSpatialZeroth G φ axes u J)
      (nativeDiscScaledSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set (NativeDiscScaledSpatialInput E) := nativeDiscScaledSpatialPrimary (E := E) ⁻¹' domain
  have hP : ContDiffOn ℝ ∞ (nativeDiscScaledSpatialPrimary (E := E)) U := by
    unfold nativeDiscScaledSpatialPrimary
    fun_prop
  have hM : MapsTo (nativeDiscScaledSpatialPrimary (E := E)) U domain := fun _ h ↦ h
  have hread := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).comp hP hM
  have hj := (contDiffOn_mixedStageCompatibleCoreSpatialComplex G φ axes u J).comp hP hM
  have hd := (contDiff_mixedStageCompatibleCoreSpatialHorizontal G φ axes u).comp_contDiffOn hP
  have hs : ContDiffOn ℝ ∞ (fun q : NativeDiscScaledSpatialInput E ↦ q.1.1.2.1) U := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : NativeDiscScaledSpatialInput E ↦ q.1.1.2.2) U := by fun_prop
  have ha : ContDiffOn ℝ ∞ (fun q : NativeDiscScaledSpatialInput E ↦ q.1.2) U := by fun_prop
  have hv := (spatialAmbientHeightField D axes).contDiff.comp_contDiffOn
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).comp_contDiffOn hP)
  exact hread.clm_apply ((hd.clm_apply hs).add (hj.clm_apply ((hd.clm_apply ht).sub (ha.smul hv))))

theorem contDiffOn_nativeDiscScaledSpatialPrincipal
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    ContDiffOn ℝ ∞ (nativeDiscScaledSpatialPrincipal G φ axes u J)
      (nativeDiscScaledSpatialPrimary (E := E) ⁻¹' domain) := by
  let U : Set (NativeDiscScaledSpatialInput E) := nativeDiscScaledSpatialPrimary (E := E) ⁻¹' domain
  let p (q : NativeDiscScaledSpatialInput E) : Jets × Fibre := (q.1.1, q.2)
  have hp : ContDiff ℝ ∞ p := by
    unfold p
    fun_prop
  have hMap : MapsTo p U (roundGraphSpatialPrimary ⁻¹' domain) := fun _ h ↦ h
  exact (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes u J).comp hp.contDiffOn hMap

/-- info: 'JainFirst.Unconditional.DiscNonlinear.contDiffOn_nativeDiscScaledSpatialPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_nativeDiscScaledSpatialPrincipal

/-- info: 'JainFirst.Unconditional.DiscNonlinear.contDiffOn_nativeDiscScaledSpatialZeroth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_nativeDiscScaledSpatialZeroth

end JainFirst.Unconditional.DiscNonlinear
