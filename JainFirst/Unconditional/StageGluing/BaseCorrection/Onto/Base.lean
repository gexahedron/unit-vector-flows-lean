module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.InterfacesBase
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Bridge
public import JainFirst.Pairwise.NativeBaseStageRegularProduct
public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseFredholm
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Package O5: the completed physical base sections are onto

`baseSectionOnto : BaseSectionOnto G φ` (no hypothesis), from `baseSectionOnto_of_chartIndependence` and package O4
(`spatialChartIndependenceH`, `Onto/Bridge.lean`).

Campaign `bcc` (survey `research/agents/stage_gluing/base_correction/PLAN.md` §2, package O5). The frozen statement
`BaseSectionOnto` (`InterfacesBase.lean:79`) from the frozen chart-independence statement `SpatialChartIndependenceH`
(`Interfaces.lean:108`, package O4), instantiated at the base stage with the same member `P`, the same weight `δ`, the
same strip `u` and the same completed physical section `C` (no new selection):

* ambient inclusion `i = sphereProductInclusion (Dart E)`, smooth (`sphereProductInclusion_contMDiff`) and isometric
  for the model norms (`norm_mvfderiv_sphereProductInclusion`, `StationarySphereFrameNorm.lean:80`);
* ambient complex structure `Jt = roundSpatialAmbientStructure (Dart E) (P.data ∅).complexStructure`
  (`SpatialAmbientStructure.lean:114,126`), smooth on the open set `univ ×ˢ sphereProductAmbientOpen` which contains
  every `(t, i x)`;
* ambient Hamiltonian field `X (t, w) = spatialAmbientHeightField (Dart E) b w` (linear in `w`); the identity `hX`
  of O4 is `spatialAmbientHeightField_eq` (`RoundGraphSpatialHeightField.lean:61`) after reading the bundled base
  Hamiltonian at time `t` as `sphereProductHeight b` (`hamiltonian_slice_eq`, from the hypothesis
  `(P.data ∅).hamiltonian = (mixedStageRoundData b).hamiltonian`). The sign is `+`: both sides of `hX` are the
  ambient image of the same `hamiltonianVectorField` of `sphereProductForm`;
* the branes `graphBranes G φ .vertex` and `nativeStageBrane ∅`, and the regularity of `u` in the realized product
  chart of the original local packet (`baseStage_nativeRegular_all_of_localPacket`,
  `NativeBaseStageRegularProduct.lean:97`, with `originalLocalPacket_nativeFields`);
* the target spatial tube `C.tube` with its realization `C.realized`, centre `C.map_zero`, and the Fredholm property
  of its derivative at `0` (`isFredholm_baseSection`, `NativeBaseStageRetainedExteriorInverseFredholm.lean:40`; the
  weight is positive by `C.realized`), read through `C.hasFDerivAt`: the derivative of `C.tube.spatialSection …` at
  `0` is literally `C.linearization`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Native.StripAnalysis JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket originalLocalPacket_nativeFields
  baseStage_nativeRegular_all_of_localPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap isFredholm_baseSection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseCorrectionOntoBaseFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The bundled base Hamiltonian at time `t` is the sphere height of the axes `b` (from the Hamiltonian identity of
`BaseSectionOnto`). -/
theorem hamiltonian_slice_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (b : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData b).hamiltonian) (t : ℝ) :
    (fun y : Dart E → UnitSphere ↦ (P.data ∅).hamiltonian (t, y)) = sphereProductHeight b := by
  funext y
  rw [hH]
  rfl

/-- **The hypothesis `hX` of O4 at the base**: the ambient height field of the axes `b` is the ambient image of the
Hamiltonian vector field of the base datum. -/
theorem spatialAmbientHeightField_baseHamiltonian {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (b : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (t : ℝ) (x : Dart E → UnitSphere) :
    (fun p : ℝ × (Dart E → Vec3) ↦ spatialAmbientHeightField (Dart E) b p.2)
        (t, sphereProductInclusion (Dart E) x) =
      mfderiv (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → Vec3) (sphereProductInclusion (Dart E)) x
        ((sphereProductForm (Dart E)).hamiltonianVectorField
          (fun y ↦ (P.data ∅).hamiltonian (t, y)) x) := by
  rw [hamiltonian_slice_eq G φ P b hH t]
  exact spatialAmbientHeightField_eq (Dart E) b x

/-- The ambient complex structure of the base datum is `C¹` at every point of the sphere product. -/
theorem contDiffAt_roundSpatialAmbientStructure_inclusion {E : Type} [Fintype E]
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E)) (Dart E → UnitSphere)
      𝓘(ℝ) ℝ ⊤) (t : ℝ) (x : Dart E → UnitSphere) :
    ContDiffAt ℝ 1 (roundSpatialAmbientStructure (Dart E) J) (t, sphereProductInclusion (Dart E) x) := by
  have hmem : (t, sphereProductInclusion (Dart E) x) ∈
      (univ ×ˢ (sphereProductAmbientOpen (Dart E) : Set (Dart E → Vec3))) :=
    ⟨mem_univ t, sphereProductInclusion_mem_ambientOpen (Dart E) x⟩
  exact ((contDiffOn_roundSpatialAmbientStructure (Dart E) J).contDiffAt
    ((isOpen_univ.prod (sphereProductAmbientOpen (Dart E)).isOpen).mem_nhds hmem)).of_le
    (by exact_mod_cast le_top)

/-- **O4 ⇒ O5.** The frozen chart-independence statement `SpatialChartIndependenceH` (package O4, the only extra
hypothesis) gives the frozen statement `BaseSectionOnto` (package O5). -/
theorem baseSectionOnto_of_chartIndependence {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hO4 : SpatialChartIndependenceH) :
    BaseSectionOnto G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P i o u b hH C hCert
  obtain ⟨gap, hAcc, hOff⟩ := originalLocalPacket_nativeFields εL hε hπ rate δ F aL hPacket
  obtain ⟨c, hc, x, hx, hmap, hzero, -, honto⟩ :=
    baseStage_nativeRegular_all_of_localPacket G φ F aL hAcc hOff P i o u
  have hreg : ActualStripStateRegular (graphBranes G φ Floer.V2.Label.vertex)
      (nativeStageBrane ∅) δ u :=
    ⟨c, hc, x, hx, hmap, hzero, honto⟩
  have hδ : 0 < δ := C.realized.2.2.2.1
  have hfd : fderiv ℝ (C.tube.spatialSection C.background C.domain C.domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ b (MixedStageCompatibleCoreMap.ofStrip G u)
        (P.data ∅).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ b (MixedStageCompatibleCoreMap.ofStrip G u)
        (P.data ∅).complexStructure)
      C.principal_smooth C.residual_smooth) 0 = C.linearization :=
    C.hasFDerivAt.fderiv
  have hF : C.linearization.IsFredholm := isFredholm_baseSection G φ P hδ.le hcap hd u b hH C hCert
  have h := hO4 (P.data ∅) (sphereProductInclusion (Dart E))
    (sphereProductInclusion_contMDiff (Dart E)) (norm_mvfderiv_sphereProductInclusion (Dart E))
    (roundSpatialAmbientStructure (Dart E) (P.data ∅).complexStructure)
    (roundSpatialAmbientStructure_apply_inclusion (Dart E) (P.data ∅).complexStructure)
    (contDiffAt_roundSpatialAmbientStructure_inclusion (P.data ∅).complexStructure)
    (fun p ↦ spatialAmbientHeightField (Dart E) b p.2)
    (spatialAmbientHeightField_baseHamiltonian G φ P b hH)
    (fun _ _ ↦ ((spatialAmbientHeightField (Dart E) b).contDiff.comp contDiff_snd).contDiffAt)
    (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) u hreg
    C.tube C.background C.domain C.domain_open _ _ C.principal_smooth C.residual_smooth
    C.realized C.map_zero (hfd ▸ hF)
  rwa [hfd] at h

/-- **Package O5** (`BaseSectionOnto`, `InterfacesBase.lean:79`), with no hypothesis: chart independence (package O4,
`spatialChartIndependenceH`, `Onto/Bridge.lean`) at the base ambient data. -/
theorem baseSectionOnto {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : BaseSectionOnto G φ :=
  baseSectionOnto_of_chartIndependence G φ spatialChartIndependenceH

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
