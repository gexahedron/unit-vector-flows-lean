module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Physical smoothness in the original ordinary disc tube

The inverse-function argument is the existing argument of
`StageCollarSobolev.ordinary_actual_displaced_smooth`, applied to an arbitrary
literal mixed-stage tube. It uses no centred equation and no zero-residual
assumption at the disc preglue. The same completed coordinate is recovered
from the smooth physical map, including the two closed-strip edges.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscPhysicalEquation

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes)) {δ : ℝ}

local notation "Ix" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Plans" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T
local notation "hphys" => mixedStageCompatibleCoreSpatialAmbient G φ axes m
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "β" => mixedStageCompatibleCoreSpatialJetAt G axes m T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every point of the actual native fibre ball lies in the true Gram domain.
The inverse is obtained from the retained tube frame itself. -/
theorem ordinary_tube_coefficient_domain
    (S : SpatialStripTube Ix (M := Dart E → UnitSphere) δ Plans)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (q : Point) (v : Fibre)
    (hv : v ∈ ball 0 S.radius) :
    (χ q,v) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m := by
  change Injective (fiberDerivative hphys (χ q,v)) ∧
    hphys (χ q,v) ∈ sphereProductAmbientOpen (Dart E)
  refine ⟨?_,?_⟩
  · intro a b h
    change fiberDerivative hphys (χ q,v) a = fiberDerivative hphys (χ q,v) b at h
    simp only [mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube q v hv] at h
    exact (S.tube_frame q v hv).symm.injective
      (injective_sphereProductInclusion_mfderiv (S.tube (q,v)) h)
  · rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube q v]
    exact sphereProductInclusion_mem_ambientOpen (Dart E) _

/-- Physical smoothness alone returns closed-strip smoothness of the same
weighted-completion representative. No coordinate regularity is a premise. -/
theorem ordinary_tube_coordinate_smooth
    (S : SpatialStripTube Ix (M := Dart E → UnitSphere) δ Plans)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    {b : StripW1p δ Plans 4} (hb : b ∈ S.region)
    (hs : ContMDiffOn 𝓘(ℝ,Point) Ix ∞ (stripMap (S.map b)) closedStrip) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) closedStrip := by
  let x : Point → Fibre := S.fullBoundedValue b
  let y : Point → Ambient := sphereProductInclusion (Dart E) ∘ stripMap (S.map b)
  have hy : ContDiffOn ℝ ∞ y closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn hs).contDiffOn
  have he : EqOn y (fun q ↦ hphys (χ q,x q)) closedStrip := by
    intro q hq
    change sphereProductInclusion (Dart E) (stripMap (S.map b) q) = hphys (χ q,x q)
    rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube q (x q)]
    rw [S.stripMap_eq_tube_fullBoundedValue hb hq]
  intro q hq
  have hx : x q ∈ ball 0 S.radius := by
    change S.fullBoundedValue b q ∈ _
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hb (closedStripValuePoint q)
  have hdom := ordinary_tube_coefficient_domain G φ axes m T S hTube q (x q) hx
  exact contDiffWithinAt_of_parametricImage
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m) hq
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T q hq)
    (S.fullBoundedValue b).continuous.continuousWithinAt (hy q hq) he
    (mixedStageCompatibleCoreSpatialRead G φ axes m (χ q,x q)) (by
      intro v
      simpa only [fiberDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
        using mixedStageCompatibleCoreSpatialRead_apply G φ axes m _ hdom v)

omit [Fintype V] [DecidableEq E] in
/-- The literal background retains the two original within-strip jets of
the physical disc insertion. -/
theorem ordinary_tube_background_smooth : ContDiffOn ℝ ∞ β closedStrip := by
  have hU : UniqueDiffOn ℝ closedStrip := by
    have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext fun z ↦ by simp
    rw [he]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  have hχ := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ χ closedStrip) closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hχ).2
  exact hχ.prodMk ((hD.clm_apply (contDiffOn_const (c := (1,0)))).prodMk
    (hD.clm_apply (contDiffOn_const (c := (0,1)))))

/-- Smooth finite coefficients on the full retained fibre ball, with the
original nonzero zeroth residual and exact actual Hamiltonian readback. -/
theorem ordinary_tube_pair_geometry
    (S : SpatialStripTube Ix (M := Dart E → UnitSphere) δ Plans)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (D : StripData (sphereProductForm (Dart E)))
    (hHeight : chordVectorField D =
      fun _ ↦ (sphereProductForm (Dart E)).hamiltonianVectorField (sphereProductHeight axes)) :
    let J := mixedStageCompatibleCoreSpatialPrincipal G φ axes m D.complexStructure
    let Z := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m D.complexStructure
    ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ J (β p.1,p.2))
        (closedStrip ×ˢ ball (0 : Fibre) S.radius) ∧
    ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ Z (β p.1,p.2))
        (closedStrip ×ˢ ball (0 : Fibre) S.radius) ∧
    ∀ q ∈ openStrip, ∀ v ∈ ball (0 : Fibre) S.radius,
      J (β q,v) = S.pairPrincipalInFrame D q v ∧
        Z (β q,v) = S.pairZerothResidualInFrame D q v := by
  dsimp only
  let K : Set (Point × Fibre) := closedStrip ×ˢ ball (0 : Fibre) S.radius
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : Point × Fibre → Point) K := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : Point × Fibre → Fibre) K := contDiff_snd.contDiffOn
  have hFeatures : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ (β p.1,p.2)) K :=
    ((ordinary_tube_background_smooth G axes m T).comp hfst (fun _ hp ↦ hp.1)).prodMk hsnd
  have hDom (p : Point × Fibre) (hp : p ∈ K) :
      (β p.1,p.2) ∈ (roundGraphSpatialPrimary (E := E)) ⁻¹'
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m :=
    ordinary_tube_coefficient_domain G φ axes m T S hTube p.1 p.2 hp.2
  refine ⟨(contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes m D.complexStructure).comp
      hFeatures hDom,
    (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ axes m D.complexStructure).comp
      hFeatures hDom,?_⟩
  intro q hq v hv
  have hd := ordinary_tube_coefficient_domain G φ axes m T S hTube q v hv
  exact ⟨mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes m T S hTube D q
      (Ioo_subset_Icc_self hq) v hv hd,
    mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes m T S hTube D hHeight q hq v hv hd⟩

end JainFirst.Unconditional.DiscPhysicalEquation
