module

public import JainFirst.Analysis.SpatialChartTranslationKernel
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationField
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.RoundReference

/-!
# Compatible-core linearization annihilates longitudinal translation

The ambient equation is exactly the physical perturbed strip equation
under the sphere-product inclusion. The differentiated ambient zero
has the same two finite coefficients as the genuine native section.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {A : StripData (sphereProductForm (Dart E))} {stage : Finset E} {i o : mixedStageChord G A stage}
  (u : Strip A i o)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))

local notation "m" => MixedStageCompatibleCoreMap.ofStrip G u

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) ι
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

/-- Pointwise, and with the literal two native jets, the spatial section
linearization annihilates the genuine longitudinal translation. -/
theorem mixedStageCompatibleCoreTranslationField_linearized_eq_zero
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (b : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, b w = mixedStageCompatibleCoreSpatialJetAt G axes m T w)
    {z : Point} (hz : z ∈ openStrip) :
    let ξ := mixedStageCompatibleCoreTranslationField G φ axes u T
    let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m (A).complexStructure
    let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m (A).complexStructure
    fderivWithin ℝ ξ closedStrip z ds + g (b z, 0) (fderivWithin ℝ ξ closedStrip z dt) +
      fderiv ℝ (fun q : Fibre ↦ f (b z, q)) 0 (ξ z) = 0 := by
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  let Λ := mixedStageCompatibleCoreSpatialAmbient G φ axes m
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m (A).complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m (A).complexStructure
  let ξ := mixedStageCompatibleCoreTranslationField G φ axes u T
  let Φ := fun p : Point × Fibre ↦ Λ (χ p.1, p.2)
  let J := roundSpatialAmbientStructure D (A).complexStructure
  let X₀ := fun p : ℝ × Ambient ↦ spatialAmbientHeightField D axes p.2
  let H := fun p : Point × Fibre ↦ mixedStageCompatibleCoreSpatialRead G φ axes m (χ p.1, p.2)
  let centre := fun w : Point ↦ S.tube (w, 0)
  have hχs := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  have hΛ : ContDiff ℝ ∞ Λ := contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m
  have hχ (w : Point) (hw : w ∈ openStrip) : ContDiffAt ℝ ∞ χ w :=
    (hχs w (Ioo_subset_Icc_self hw)).contDiffAt (stripClosed_mem_nhds hw)
  have hs : ContDiffAt ℝ 2 Φ (z, 0) :=
    (hΛ.contDiffAt.comp (z, 0)
      (((hχ z hz).comp (z, 0) contDiffAt_fst).prodMk contDiffAt_snd)).of_le (by simp)
  have hξC := contDiffOn_mixedStageCompatibleCoreTranslationField G φ axes u T z (Ioo_subset_Icc_self hz)
  have hξ : DifferentiableAt ℝ ξ z :=
    (hξC.contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hC (w : Point) : Φ (w, 0) = ι (centre w) :=
    mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube w 0
  have hCentre : centre = stripMap u.map :=
    funext (mixedStageCompatibleCoreTranslationTube_centre G φ axes u T S hTube)
  have hP (w : Point) : (χ w, (0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m :=
    mixedStageCompatibleCoreTranslationCentre_mem_coefficientDomain G φ axes u T w
  have hJ : DifferentiableAt ℝ J (z.2, Φ (z, 0)) := by
    let U := (univ : Set ℝ) ×ˢ sphereProductAmbientOpen D
    have hU : IsOpen U := isOpen_univ.prod (sphereProductAmbientOpen D).isOpen
    have hmem : (z.2, Φ (z, 0)) ∈ U :=
      ⟨mem_univ _, (hP z).2⟩
    exact ((contDiffOn_roundSpatialAmbientStructure D (A).complexStructure _ hmem).contDiffAt
      (hU.mem_nhds hmem)).differentiableAt (by simp)
  have hX : DifferentiableAt ℝ X₀ (z.2, Φ (z, 0)) :=
    ((spatialAmbientHeightField D axes).differentiableAt.comp _
      differentiableAt_snd)
  have hReadDiff : DifferentiableAt ℝ (fun q ↦ H (z, q)) 0 := by
    have hOpen := isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m
    have hRead := ((contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes m) (χ z, 0) (hP z)).contDiffAt
      (hOpen.mem_nhds (hP z))
    exact (hRead.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hVertical (w : Point) (q : Fibre) :
      chartFibreFDeriv Φ w q = fiberDerivative Λ (χ w, q) :=
    chartFibreFDeriv_eq_comp_inr (hΛ.differentiable (by simp) (χ w, q))
  have hBase (w : Point) (hw : w ∈ openStrip) (q : Fibre) (e : Point) :
      chartBaseFDeriv Φ w q e =
        mixedStageCompatibleCoreSpatialHorizontal G φ axes m (χ w, q) (fderivWithin ℝ χ closedStrip w e) := by
    have hD := (hχ w hw).differentiableAt (by simp)
    have hi := hD.hasFDerivAt.prodMk (hasFDerivAt_const q w)
    have hΦ : fderiv ℝ (Λ ∘ fun p : Point ↦ (χ p, q)) w =
        (fderiv ℝ Λ (χ w, q)).comp ((fderiv ℝ χ w).prod 0) :=
      ((hΛ.differentiable (by simp) (χ w, q)).hasFDerivAt.comp w hi).fderiv
    change fderiv ℝ (Λ ∘ fun p : Point ↦ (χ p, q)) w e = _
    rw [hΦ, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw)]
    rfl
  have hBaseT (w : Point) (hw : w ∈ openStrip) (e : Point) :
      chartBaseFDeriv Φ w 0 e =
        dι (centre w) (mfderiv 𝓘(ℝ, Point) Iₛ centre w e) :=
    (hBase w hw 0 e).trans (mixedStageCompatibleCoreSpatialHorizontal_eq_tube G φ axes m T S hTube w hw 0
      (mem_ball_self S.radius_pos) e)
  have hInv : LeftInverse (H (z, 0)) (chartFibreFDeriv Φ z 0) := by
    intro a
    rw [hVertical]
    exact mixedStageCompatibleCoreSpatialRead_apply G φ axes m _ (hP z) a
  have hVel : ∀ᶠ w in 𝓝 z, chartFibreFDeriv Φ w 0 (ξ w) = chartBaseFDeriv Φ w 0 ds := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
    have hPhys : (fun y : Point ↦ Φ (y, 0)) = ι ∘ stripMap u.map := by
      funext y
      exact (hC y).trans (congrArg ι (congrFun hCentre y))
    let e := S.tube_frame w 0 (mem_ball_self S.radius_pos)
    let d := mfderiv 𝓘(ℝ, Point) Iₛ centre w ds
    have hξ' : ξ w = e d := by
      change H (w, 0) (fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip w ds) = _
      rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw), ← hPhys]
      change H (w, 0) (chartBaseFDeriv Φ w 0 ds) = _
      rw [hBaseT w hw ds]
      exact mixedStageCompatibleCoreSpatialRead_eq_tube G φ axes m T S hTube w 0 (mem_ball_self S.radius_pos) (hP w) d
    rw [hξ', hVertical, mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube w 0
      (mem_ball_self S.radius_pos), hBaseT w hw ds]
    exact congrArg (dι (centre w)) (e.symm_apply_apply d)
  have hSolution : ∀ᶠ w in 𝓝 z, spatialChartPerturbedCRResidual Φ
      (fun w x ↦ J (w.2, x)) (fun w x ↦ X₀ (w.2, x)) ds dt w 0 = 0 := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
    have hXw : X₀ (w.2, Φ (w, 0)) =
        dι (centre w) (chordVectorField A w.2 (centre w)) := by
      change spatialAmbientHeightField D axes (Φ (w, 0)) = _
      rw [hC, spatialAmbientHeightField_eq, mixedStageCompatibleCore_chordVectorField axes hH]
    have hJw (a : Fibre) : J (w.2, Φ (w, 0)) (dι (centre w) a) =
        dι (centre w) ((A).complexStructure.tangentEndomorphism (w.2, centre w) a) := by
      rw [hC]
      exact roundSpatialAmbientStructure_apply_inclusion D (A).complexStructure w.2 (centre w) a
    have hEq :
        (mfderiv 𝓘(ℝ, Point) Iₛ centre w ds : Fibre) +
          (A).complexStructure.tangentEndomorphism (w.2, centre w)
            ((mfderiv 𝓘(ℝ, Point) Iₛ centre w dt : Fibre) - chordVectorField A w.2 (centre w)) = 0 := by
      rw [hCentre]
      exact u.equation w hw
    change chartBaseFDeriv Φ w 0 ds + J (w.2, Φ (w, 0))
      (chartBaseFDeriv Φ w 0 dt - X₀ (w.2, Φ (w, 0))) = 0
    rw [hBaseT w hw ds, hBaseT w hw dt, hXw]
    let D₀ : Fibre →L[ℝ] Ambient := dι (centre w)
    let a : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ centre w ds
    let c : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ centre w dt
    let x₀ : Fibre := chordVectorField A w.2 (centre w)
    let Ja : Fibre := (A).complexStructure.tangentEndomorphism (w.2, centre w) (c - x₀)
    change D₀ a + J (w.2, Φ (w, 0)) (D₀ c - D₀ x₀) = 0
    have hJ' : J (w.2, Φ (w, 0)) (D₀ (c - x₀)) = D₀ Ja := hJw (c - x₀)
    have hE : a + Ja = 0 := hEq
    rw [← map_sub D₀ c x₀, hJ', ← map_add, hE, map_zero]
  have hZero := spatialChartPerturbedCR_translation_eq_zero hs hJ hX hReadDiff hξ hInv hVel hSolution
  have htime := mixedStageCompatibleCoreSpatialFeatureMap_time G axes m T (Ioo_subset_Icc_self hz)
  have hJp : g (b z, 0) = (H (z, 0)).comp ((J (z.2, Φ (z, 0))).comp (chartFibreFDeriv Φ z 0)) := by
    rw [hJet z (Ioo_subset_Icc_self hz), hVertical]
    change (H (z, 0)).comp ((J ((χ z).1, Φ (z, 0))).comp (fiberDerivative Λ (χ z, 0))) = _
    rw [htime]
  have hFp : (fun q : Fibre ↦ f (b z, q)) = fun q ↦ H (z, q) (spatialChartPerturbedCRResidual Φ
      (fun w x ↦ J (w.2, x)) (fun w x ↦ X₀ (w.2, x)) ds dt z q) := by
    funext q
    rw [hJet z (Ioo_subset_Icc_self hz)]
    change H (z, q) (mixedStageCompatibleCoreSpatialHorizontal G φ axes m (χ z, q)
      (fderivWithin ℝ χ closedStrip z ds) + J ((χ z).1, Φ (z, q))
        (mixedStageCompatibleCoreSpatialHorizontal G φ axes m (χ z, q) (fderivWithin ℝ χ closedStrip z dt) -
          X₀ (z.2, Φ (z, q)))) = _
    rw [htime, ← hBase z hz q ds, ← hBase z hz q dt]
    rfl
  change fderivWithin ℝ ξ closedStrip z ds + g (b z, 0) (fderivWithin ℝ ξ closedStrip z dt) +
    fderiv ℝ (fun q : Fibre ↦ f (b z, q)) 0 (ξ z) = 0
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz), hJp, hFp]
  exact hZero

end JainFirst.Pairwise
