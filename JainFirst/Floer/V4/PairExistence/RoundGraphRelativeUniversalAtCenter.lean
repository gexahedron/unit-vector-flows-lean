module

public import JainFirst.Floer.V4.PairExistence.RoundGraphAmbientParameterAction
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCutoffTails
public import JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests
public import JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalAlgebra
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.StripComplexRealization
import all JainFirst.Floer.Strip

/-! Relative transversality at a nonstationary strip in its actual center chart. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block.F3 JainFirst.UREG
open JainFirst.Native.Slice.Block (continuous_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {Collar : Set (Dart E → UnitSphere)}
  (A : RoundGraphRelativeHilbertPair G φ X Y Collar) (a₀ : HilbertParameters)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "i" => sphereProductInclusion D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Ref" => roundGraphHeightPairData G φ X Y
local notation "L" Z => V2.decoratedLabels G Z
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Ω" => openComplexStrip
local notation "ν" => (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {input output : HamiltonianChord (A.data a₀) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (v : Strip (A.data a₀) input output)

local notation "u" => HeightGraphStripMap.ofStrip G X Y v

variable {δ : ℝ} (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
  (HeightGraphStripMap.ofStrip G X Y v)))
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y v) T))

local notation "g₀" => roundGraphSpatialPrincipal G φ u (StripData.complexStructure (A.data a₀))
local notation "f₀" => roundGraphSpatialZerothResidual G φ u (StripData.complexStructure (A.data a₀))
local notation "Y₀" => StripLp (E := Fibre) 4

/-- Actual Hamiltonian-adjusted motion and injectivity in the physical
free region make the combined linearization onto at the exact same center.
The only state Fredholm premise concerns its own original weighted carrier. -/
theorem surjective_roundGraphRelativeJoint_partials
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T) (hMap : S.map 0 = v.map)
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u T w)
    (U : Set Jets) (hU : IsOpen U)
    (hg₀ : ContDiffOn ℝ ∞ g₀ (U ×ˢ ball (0 : Fibre) S.radius))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (U ×ˢ ball (0 : Fibre) S.radius))
    (hBg : background ∈ boundedCompositionDomain U)
    (hFred : (S.spatialLinearization background U hU g₀ f₀ hg₀ hf₀).IsFredholm)
    (dParam : HilbertParameters →L[ℝ] Y₀)
    (hParam : ∀ a : HilbertParameters, dParam a =ᵐ[μ] fun w ↦
      Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S A.data a₀ a w)
    (hCollar : ∀ g : HamiltonianChord Ref (L X) (L Y), g.val chordStart ∈ interior Collar)
    {W : Set Point} (hW : IsOpen W) (hWne : W.Nonempty)
    (hFree : ∀ w ∈ W, w ∈ openStrip ∧
      (w.2, stripMap v.map w) ∈ chordFlowFreeTarget Ref Collar ∧
      stripTimeDerivative (A.data a₀) v.map w ≠ 0 ∧
      (𝓝 (w.2, stripMap v.map w)).comap (fun z ↦ (z.2, stripMap v.map z)) ≤ 𝓝 w) :
    Surjective ((S.spatialLinearization background U hU g₀ f₀ hg₀ hf₀).coprod dParam) := by
  let e := Complex.equivRealProdCLM
  let c := (nativeComplexStripLpEquiv (V := Fibre) 4).toContinuousLinearEquiv
  let L₀ := S.spatialLinearization background U hU g₀ f₀ hg₀ hf₀
  let Lc := c.toContinuousLinearMap.comp L₀
  let Bc := c.toContinuousLinearMap.comp dParam
  have hL : Lc.IsFredholm := c.isFredholm.comp hFred
  obtain ⟨V₀, r, _, hr, hRange, hProd⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  have hDomain (w : Point) (_ : w ∈ closedStrip) :
      (roundGraphSpatialFeatureMap G φ u T w, 0) ∈ roundGraphSpatialCoefficientDomain G φ u :=
    hProd ⟨hRange (mem_range_self _), mem_ball_self hr⟩
  have hSquare (w : Point) (hw : w ∈ openStrip) : (g₀ (background w, 0)).comp (g₀ (background w, 0)) =
      -ContinuousLinearMap.id ℝ Fibre := by
    have hc := Ioo_subset_Icc_self hw
    rw [hJet w hc]
    exact roundGraphSpatialPrincipal_square_neg G φ u T S hTube (A.data a₀) w hc 0
      (mem_ball_self S.radius_pos) (hDomain w hc)
  obtain ⟨Jcr, Scr, hJcr, hScr, hJsq, hTests⟩ := S.spatialLinearization_interiorTests background U hU
    g₀ f₀ hg₀ hf₀ hBg (contDiffOn_roundGraphSpatialJetBackground_open G φ u T background hJet) hSquare
  obtain ⟨R, hR, hRead⟩ := exists_roundGraphCutoffAmbientParameterAction G φ A a₀ u T S hTube hDomain
  have hRead' (w : Point) (hw : w ∈ openStrip) : R w =
      A.cutoff (w.2, i (S.tube (w, 0))) • roundGraphAmbientParameterAction G φ A a₀ S w := hRead hw
  obtain ⟨R₀, hR₀, hTail⟩ := exists_roundGraphRelativeHilbertPair_cutoffWindow G φ A a₀ S v hMap hCollar
  have hRtail (w : Point) (hw : w ∈ openStrip) (hRw : R₀ ≤ |w.1|) : R w = 0 := by
    rw [hRead' w hw, hTail w (Ioo_subset_Icc_self hw) hRw]
    exact zero_smul ℝ (roundGraphAmbientParameterAction G φ A a₀ S w)
  let q (w : Point) : ℝ × Mₛ := (w.2, stripMap v.map w)
  let j (x : ℝ × Mₛ) : ℝ × Ambient := (x.1, i x.2)
  have hq : Continuous q := continuous_snd.prodMk (v.map.continuous.comp
    ((continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
  have hi : Isometry i := Isometry.of_dist_eq (fun x y ↦ by rw [dist_pi_def, dist_pi_def]; rfl)
  have hjIso : Isometry j := isometry_id.prodMap hi
  have hj : IsInducing j := hjIso.isUniformInducing.isInducing
  let q' : C(ℂ, ℝ × Ambient) := ⟨j ∘ q ∘ e, hj.continuous.comp (hq.comp e.continuous)⟩
  let Wc := e ⁻¹' W
  have hWΩ : Wc ⊆ Ω := fun z hz ↦ (hFree (e z) hz).1
  have hWc : IsOpen Wc := hW.preimage e.continuous
  have hWcne : Wc.Nonempty := hWne.preimage e.surjective
  have hTubeMap : (fun w : Point ↦ S.tube (w, 0)) = stripMap v.map := by
    rw [roundGraphSpatialTube_center_eq_stripMap, hMap]
  have hFree' (z : ℂ) (hz : z ∈ Wc) : q' z ∈ interior (A.support : Set (ℝ × Ambient)) ∧
      |z.re| ≤ R₀ ∧ Surjective (R (z.re, z.im)) := by
    let w := e z
    obtain ⟨hw, hFreeW, hVel, _⟩ := hFree w hz
    have hχ : A.cutoff (w.2, i (S.tube (w, 0))) ≠ 0 := by
      rw [congrFun hTubeMap w]
      exact (A.cutoff_support (q w)).2 hFreeW
    have hBound : |w.1| ≤ R₀ := by
      by_contra! hFar
      exact hχ (hTail w (Ioo_subset_Icc_self hw) hFar.le)
    have hSurj := surjective_roundGraphAmbientParameterAction G φ A a₀ S w (by
      change _ - chordVectorField (A.data a₀) w.2 _ ≠ 0
      rw [hTubeMap, congrFun hTubeMap w, chordVectorField]
      exact hVel)
    refine ⟨A.coverage ⟨Ioo_subset_Icc_self hw, mem_range_self _⟩, hBound, ?_⟩
    change Surjective (R w)
    rw [hRead' w hw]
    intro y
    obtain ⟨b, hb⟩ := hSurj ((A.cutoff (w.2, i (S.tube (w, 0))))⁻¹ • y)
    refine ⟨b, ?_⟩
    rw [smul_apply, hb, smul_smul, mul_inv_cancel₀ hχ, one_smul]
  have hInj (z : ℂ) (hz : z ∈ Wc) : (𝓝 (q' z)).comap q' ≤ 𝓝 z := by
    change (𝓝 (j (q (e z)))).comap (j ∘ q ∘ e) ≤ 𝓝 z
    rw [← Filter.comap_comap, ← Filter.comap_comap, ← hj.nhds_eq_comap]
    exact (Filter.comap_mono (hFree (e z) hz).2.2.2).trans
      (e.toHomeomorph.isInducing.nhds_eq_comap z).symm.le
  let θ := OpenPartialHomeomorph.univBall (0 : HilbertParameters) A.radius
  let dθ := fderiv ℝ θ a₀
  have hdθ : Surjective dθ := surjective_fderiv_univBall A.radius_pos a₀
  have hBc (a : HilbertParameters) : Bc a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      R (z.re, z.im) (smoothAmbientHilbertMap A.support (dθ a) (q' z)) := by
    have hmp := stripRealProd_measurePreserving.quasiMeasurePreserving
    filter_upwards [nativeComplexStripLpEquiv_ae 4 (dParam a), hmp.ae_eq_comp (hParam a),
      ae_restrict_mem openComplexStrip.isOpen.measurableSet] with z h₁ h₂ hz
    let w : Point := (z.re, z.im)
    change (Bc a) z = (dParam a) w at h₁
    change (dParam a) w = Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S A.data a₀ a w at h₂
    rw [h₁, h₂, roundGraphRelativeParameterValue_eq_ambientAction G φ A a₀ S a w,
      show R (z.re, z.im) = _ from hRead' w (show w ∈ openStrip from hz)]
    rw [congrFun hTubeMap w, smul_apply]
    rfl
  have hOnto := surjective_stripWeightedUniversal_of_hilbertWindow Lc Bc hL δ hR₀
    (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJsq hTests
    A.support q' R hR.continuousOn hRtail dθ hdθ hBc hWc hWcne hWΩ hFree' hInj
  intro f
  obtain ⟨b, hb⟩ := hOnto (c f)
  refine ⟨b, c.injective ?_⟩
  change c (L₀ b.1 + dParam b.2) = c f
  rw [map_add]
  exact hb

end JainFirst.Floer.V4
