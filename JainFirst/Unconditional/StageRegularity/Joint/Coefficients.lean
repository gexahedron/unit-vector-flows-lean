module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.Data
import all JainFirst.Native.BlockF2TraceBound
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Family smoothness, background regularity and the square of the mixed coefficients (package F)

Mixed-stage ports of the first-height template files
`RoundGraphSpatialFamilyCoefficients.lean`, `RoundGraphSpatialJetRegularity.lean` and
`RoundGraphSpatialPrincipalAlgebra.lean` (principal square), for the coefficient maps of the
actual tube of a compatible core `u : MixedStageCompatibleCoreMap G s`
(`Pairwise/MixedStageCompatibleCoreSpatialCoefficients.lean`):

* the ambient complex structure, the principal coefficient and the zeroth residual are jointly
  smooth in a Banach parameter `p` and the finite jet features, for every jointly smooth family
  `J : Λ → ContMDiffAlmostComplexStructureFamily …` (`JointStripComplexSmooth J`);
* the zeroth residual depends on the structure only through its tangent endomorphism at the actual
  tube point;
* the true jet background is smooth on the closed (and open) strip;
* the principal coefficient read at the true jet has square `-1`.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D

/-! ## Joint smoothness in a Banach parameter -/

/-- Joint smoothness of the actual ambient complex structure of the mixed tube on the coefficient
domain, in a Banach parameter and the finite features. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialComplex_family {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (J : Λ → ContMDiffAlmostComplexStructureFamily
      (sphereProductModel (Dart E)) (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (hJ : JointStripComplexSmooth J) :
    ContDiffOn ℝ ∞
      (fun p : Λ × (Features × Fibre) ↦ mixedStageCompatibleCoreSpatialComplex G φ axes u (J p.1) p.2)
      (univ ×ˢ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) := by
  let L (q : Λ × (Features × Fibre)) : Λ × (ℝ × Ambient) :=
    (q.1, q.2.1.1, mixedStageCompatibleCoreSpatialAmbient G φ axes u q.2)
  have hp : ContDiff ℝ ∞ L := by
    exact contDiff_fst.prodMk (((contDiff_fst.comp contDiff_fst).comp contDiff_snd).prodMk
      ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).comp contDiff_snd))
  apply (contDiffOn_roundSpatialAmbientStructure_family D J hJ).comp hp.contDiffOn
  exact fun _ h ↦ ⟨mem_univ _, mem_univ _, h.2.2⟩

/-- The actual principal coefficient of the mixed tube depends smoothly on both the Banach
parameter and the full finite jet features. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialPrincipal_family {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (J : Λ → ContMDiffAlmostComplexStructureFamily
      (sphereProductModel (Dart E)) (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (hJ : JointStripComplexSmooth J) :
    ContDiffOn ℝ ∞
      (fun q : Λ × (Jets × Fibre) ↦ mixedStageCompatibleCoreSpatialPrincipal G φ axes u (J q.1) q.2)
      (univ ×ˢ (roundGraphSpatialPrimary ⁻¹'
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)) := by
  let relDom : Set (Λ × (Jets × Fibre)) := univ ×ˢ (roundGraphSpatialPrimary ⁻¹'
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
  let a (q : Λ × (Jets × Fibre)) := roundGraphSpatialPrimary q.2
  have ha : ContDiff ℝ ∞ a := contDiff_roundGraphSpatialPrimary.comp contDiff_snd
  have hR := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).comp ha.contDiffOn
    (show MapsTo a relDom (mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
      from fun _ h ↦ h.2)
  have hC := (contDiffOn_mixedStageCompatibleCoreSpatialComplex_family G φ axes u J hJ).comp
    (contDiff_fst.prodMk ha).contDiffOn
    (show MapsTo (fun q : Λ × (Jets × Fibre) ↦ (q.1, a q)) relDom
      (univ ×ˢ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
      from fun _ h ↦ ⟨mem_univ _, h.2⟩)
  have hD := (contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes u).comp_contDiffOn
    (s := relDom) ha.contDiffOn
  exact hR.clm_comp (hC.clm_comp hD)

/-- The actual unfactored residual of the mixed tube is jointly smooth in the parameter and the
features. It includes the height vector field and need only vanish at the reference parameter. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual_family {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (J : Λ → ContMDiffAlmostComplexStructureFamily
      (sphereProductModel (Dart E)) (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (hJ : JointStripComplexSmooth J) :
    ContDiffOn ℝ ∞
      (fun q : Λ × (Jets × Fibre) ↦
        mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (J q.1) q.2)
      (univ ×ˢ (roundGraphSpatialPrimary ⁻¹'
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)) := by
  let relDom : Set (Λ × (Jets × Fibre)) := univ ×ˢ (roundGraphSpatialPrimary ⁻¹'
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
  let a (q : Λ × (Jets × Fibre)) := roundGraphSpatialPrimary q.2
  have ha : ContDiff ℝ ∞ a := contDiff_roundGraphSpatialPrimary.comp contDiff_snd
  have hR := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).comp ha.contDiffOn
    (show MapsTo a relDom (mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
      from fun _ h ↦ h.2)
  have hC := (contDiffOn_mixedStageCompatibleCoreSpatialComplex_family G φ axes u J hJ).comp
    (contDiff_fst.prodMk ha).contDiffOn
    (show MapsTo (fun q : Λ × (Jets × Fibre) ↦ (q.1, a q)) relDom
      (univ ×ˢ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
      from fun _ h ↦ ⟨mem_univ _, h.2⟩)
  have hH := (contDiff_mixedStageCompatibleCoreSpatialHorizontal G φ axes u).comp_contDiffOn
    ha.contDiffOn (s := relDom)
  have hs : ContDiffOn ℝ ∞ (fun q : Λ × (Jets × Fibre) ↦ q.2.1.2.1) relDom := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : Λ × (Jets × Fibre) ↦ q.2.1.2.2) relDom := by fun_prop
  have hv := ((spatialAmbientHeightField D axes).contDiff.comp
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).comp ha)).contDiffOn (s := relDom)
  exact hR.clm_apply ((hH.clm_apply hs).add (hC.clm_apply ((hH.clm_apply ht).sub hv)))

/-- Equality of the genuine vertical tangent operators at the actual tube point gives equality of
the physical zeroth residuals there. -/
theorem mixedStageCompatibleCoreSpatialZerothResidual_eq_of_tangentEndomorphism
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (J K : ContMDiffAlmostComplexStructureFamily
      (sphereProductModel (Dart E)) (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (q : Jets × Fibre) (y : Pt)
    (hy : mixedStageCompatibleCoreSpatialAmbient G φ axes u (roundGraphSpatialPrimary q) =
      sphereProductInclusion D y)
    (h : J.tangentEndomorphism ((roundGraphSpatialPrimary q).1.1, y) =
      K.tangentEndomorphism ((roundGraphSpatialPrimary q).1.1, y)) :
    mixedStageCompatibleCoreSpatialZerothResidual G φ axes u J q =
      mixedStageCompatibleCoreSpatialZerothResidual G φ axes u K q := by
  have hcomplex : mixedStageCompatibleCoreSpatialComplex G φ axes u J (roundGraphSpatialPrimary q) =
      mixedStageCompatibleCoreSpatialComplex G φ axes u K (roundGraphSpatialPrimary q) := by
    change roundSpatialAmbientStructure D J ((roundGraphSpatialPrimary q).1.1,
        mixedStageCompatibleCoreSpatialAmbient G φ axes u (roundGraphSpatialPrimary q)) =
      roundSpatialAmbientStructure D K ((roundGraphSpatialPrimary q).1.1,
        mixedStageCompatibleCoreSpatialAmbient G φ axes u (roundGraphSpatialPrimary q))
    rw [hy]
    unfold roundSpatialAmbientStructure spatialAmbientStructure
    dsimp only [Prod.fst, Prod.snd]
    rw [sphereProductNormalize_inclusion D, h]
  simp only [mixedStageCompatibleCoreSpatialZerothResidual, hcomplex]

/-! ## Regularity of the true jet background -/

/-- Both actual within-derivative slots of the mixed feature map are smooth on the closed
strip. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialJetAt (G : Graph V E)
    (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (u.straightened axes)) :
    ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialJetAt G axes u T) Floer.closedStrip := by
  let f := mixedStageCompatibleCoreSpatialFeatureMap G axes u T
  have hf := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes u T
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ f Floer.closedStrip) Floer.closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin uniqueDiffOn_closedStrip).1 hf).2
  exact hf.prodMk ((hD.clm_apply (contDiffOn_const (c := (1, 0)))).prodMk
    (hD.clm_apply (contDiffOn_const (c := (0, 1)))))

/-- A bounded background equal to the true jet on the closed strip is smooth there. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialJetBackground
    (G : Graph V E) (axes : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened axes))
    (b : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, b w = mixedStageCompatibleCoreSpatialJetAt G axes u T w) :
    ContDiffOn ℝ ∞ b Floer.closedStrip :=
  (contDiffOn_mixedStageCompatibleCoreSpatialJetAt G axes u T).congr hJet

/-- The same background is smooth on the open strip used for the weak interior equation. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialJetBackground_open
    (G : Graph V E) (axes : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened axes))
    (b : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, b w = mixedStageCompatibleCoreSpatialJetAt G axes u T w) :
    ContDiffOn ℝ ∞ b Floer.openStrip :=
  (contDiffOn_mixedStageCompatibleCoreSpatialJetBackground G axes u T b hJet).mono
    (fun _ hw ↦ Ioo_subset_Icc_self hw)

/-! ## The principal square -/

/-- At every represented displacement the true nonlinear principal coefficient of the mixed tube,
read at the true jet, has square minus the identity. -/
theorem mixedStageCompatibleCoreSpatialPrincipal_square_neg [Fintype V] [DecidableEq E]
    (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (u.straightened axes)) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (A : StripData σ) (w : Point) (hw : w ∈ Floer.closedStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius)
    (hq : (mixedStageCompatibleCoreSpatialFeatureMap G axes u T w, x) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) :
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure
        (mixedStageCompatibleCoreSpatialJetAt G axes u T w, x)).comp
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure
        (mixedStageCompatibleCoreSpatialJetAt G axes u T w, x)) =
      -ContinuousLinearMap.id ℝ Fibre := by
  rw [mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes u T S hTube A w hw x hx hq]
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  let e : Fibre ≃L[ℝ] Fibre := S.tube_frame w x hx
  let J : Fibre →L[ℝ] Fibre := A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x))
  have hJ : J.comp J = -ContinuousLinearMap.id ℝ Fibre :=
    A.complexStructure.square_neg (w.2, S.tube (w, x))
  have hJv (a : Fibre) : J (J a) = -a := DFunLike.congr_fun hJ a
  change e (J (e.symm (e (J (e.symm v))))) = -v
  rw [e.symm_apply_apply, hJv, map_neg, e.apply_symm_apply]

end JainFirst.Unconditional.StageRegularity
