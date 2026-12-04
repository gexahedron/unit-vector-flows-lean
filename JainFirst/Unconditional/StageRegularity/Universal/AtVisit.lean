module

public import JainFirst.Unconditional.StageRegularity.Universal.AmbientAction
public import JainFirst.Unconditional.StageRegularity.Joint.Coefficients
public import JainFirst.Unconditional.StagePerturbation.ConsumerFit
public import JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests
public import JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.StripComplexRealization
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Universal surjectivity at a visit of a nonstationary strip (package U)

Mixed-stage port of the first-height template `RoundGraphRelativeUniversalAtCenter.lean`
(`surjective_roundGraphRelativeJoint_partials`), for a strip `v` of a datum `fam.data p₀` of the
height-stage family at any stage, in an actual centred tube of the compatible core of `v`.

The state partial is the spatial linearization (Fredholm by hypothesis); the parameter partial
is the weighted parameter value. On the interior complex strip the state partial satisfies the
classical interior tests (`spatialLinearization_interiorTests`, with the principal square `-1` and
the smooth jet background of package F); the parameter partial is the weighted cutoff ambient
action (`exists_mixedStageCutoffAmbientParameterAction`) on the family's Hilbert dictionary
(`mixedStageRelativeParameterValue_eq_ambientAction`); the cutoff vanishes on both tails
(`exists_heightStagePerturbation_cutoffWindow`, the frozen chord neighbourhood); at the visits the
tube point is in the interior of the family's support (`fam.coverage`), the cutoff is nonzero
(`fam.cutoff_support`), the action is onto (`surjective_mixedStageAmbientParameterAction`, nonzero
Hamiltonian-adjusted time derivative) and the time–target map is injective. The general
`surjective_stripWeightedUniversal_of_hilbertWindow` then makes the combined derivative onto.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block.F3
open JainFirst.Unconditional.StagePerturbation JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "ι" => sphereProductInclusion D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Ω" => openComplexStrip
local notation "ν" => (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Universal surjectivity at a visit.** At a strip `v` of the family datum `fam.data p₀` (any
stage), in a centred tube `S` of the compatible core of `v` with the true jet background, a
Fredholm state linearization and a parameter derivative `dParam` given by the weighted parameter
value, an open nonempty set of visits (open strip, free target of the collar `U`, nonzero
Hamiltonian-adjusted time derivative, time–target injectivity) makes the combined derivative
`(state partial) ⊕ dParam` onto. -/
theorem surjective_mixedStageJoint_partials (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (a : D → Vec3) {U : Set Pt} (fam : HeightStagePerturbation a U) (hU : FrozenCollars G a U)
    (p₀ : Λ) {s : Finset E} {i o : mixedStageChord G (fam.data p₀) s}
    (v : Strip (fam.data p₀) i o)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := Pt) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ a (MixedStageCompatibleCoreMap.ofStrip G v) T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a
      (MixedStageCompatibleCoreMap.ofStrip G v) T)
    (hMap : S.map 0 = v.map) (bg : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip,
      bg w = mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G v) T w)
    (W : Set Jets) (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialPrincipal G φ a (MixedStageCompatibleCoreMap.ofStrip G v)
        (fam.data p₀).complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius))
    (hf : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialZerothResidual G φ a (MixedStageCompatibleCoreMap.ofStrip G v)
        (fam.data p₀).complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius))
    (hBg : bg ∈ boundedCompositionDomain W)
    (hFred : (S.spatialLinearization bg W hW _ _ hg hf).IsFredholm)
    (dParam : Λ →L[ℝ] StripLp (E := Fibre) 4)
    (hParam : ∀ q : Λ, dParam q =ᵐ[μ] fun w ↦
      Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S fam.data p₀ q w)
    {Vis : Set Point} (hVis : IsOpen Vis) (hVisne : Vis.Nonempty)
    (hFree : ∀ w ∈ Vis, w ∈ Floer.openStrip ∧
      (w.2, stripMap v.map w) ∈ chordFlowFreeTarget (mixedStageRoundData a) U ∧
      stripTimeDerivative (fam.data p₀) v.map w ≠ 0 ∧
      (𝓝 (w.2, stripMap v.map w)).comap (fun z ↦ (z.2, stripMap v.map z)) ≤ 𝓝 w) :
    Surjective ((S.spatialLinearization bg W hW _ _ hg hf).coprod dParam) := by
  let u := MixedStageCompatibleCoreMap.ofStrip G v
  let g₀ := mixedStageCompatibleCoreSpatialPrincipal G φ a u (fam.data p₀).complexStructure
  let f₀ := mixedStageCompatibleCoreSpatialZerothResidual G φ a u (fam.data p₀).complexStructure
  let e := Complex.equivRealProdCLM
  let c := (nativeComplexStripLpEquiv (V := Fibre) 4).toContinuousLinearEquiv
  let L₀ := S.spatialLinearization bg W hW g₀ f₀ hg hf
  let Lc := c.toContinuousLinearMap.comp L₀
  let Bc := c.toContinuousLinearMap.comp dParam
  have hL : Lc.IsFredholm := c.isFredholm.comp hFred
  obtain ⟨V₀, r, _, hr, hRange, hProd⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ a u T
  have hDomain (w : Point) (_ : w ∈ Floer.closedStrip) :
      (mixedStageCompatibleCoreSpatialFeatureMap G a u T w, 0) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ a u :=
    hProd ⟨hRange (mem_range_self _), mem_ball_self hr⟩
  have hSquare (w : Point) (hw : w ∈ Floer.openStrip) : (g₀ (bg w, 0)).comp (g₀ (bg w, 0)) =
      -ContinuousLinearMap.id ℝ Fibre := by
    have hc := Ioo_subset_Icc_self hw
    rw [hJet w hc]
    exact mixedStageCompatibleCoreSpatialPrincipal_square_neg G φ a u T S hTube (fam.data p₀) w hc 0
      (mem_ball_self S.radius_pos) (hDomain w hc)
  obtain ⟨Jcr, Scr, hJcr, hScr, hJsq, hTests⟩ := S.spatialLinearization_interiorTests bg W hW
    g₀ f₀ hg hf hBg (contDiffOn_mixedStageCompatibleCoreSpatialJetBackground_open G a u T bg hJet)
    hSquare
  obtain ⟨R, hR, hRead⟩ := exists_mixedStageCutoffAmbientParameterAction G φ fam p₀ u T S hTube
    hDomain
  have hRead' (w : Point) (hw : w ∈ Floer.openStrip) : R w =
      fam.cutoff (w.2, ι (S.tube (w, 0))) • mixedStageAmbientParameterAction fam p₀ S w :=
    hRead hw
  obtain ⟨R₀, hR₀, hTail⟩ := exists_heightStagePerturbation_cutoffWindow G hU fam p₀ S v hMap
  have hRtail (w : Point) (hw : w ∈ Floer.openStrip) (hRw : R₀ ≤ |w.1|) : R w = 0 := by
    rw [hRead' w hw, hTail w (Ioo_subset_Icc_self hw) hRw]
    exact zero_smul ℝ (mixedStageAmbientParameterAction fam p₀ S w)
  let q (w : Point) : ℝ × Pt := (w.2, stripMap v.map w)
  let j (x : ℝ × Pt) : ℝ × Ambient := (x.1, ι x.2)
  have hq : Continuous q := continuous_snd.prodMk (v.map.continuous.comp
    ((continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
  have hi : Isometry ι := Isometry.of_dist_eq (fun x y ↦ by rw [dist_pi_def, dist_pi_def]; rfl)
  have hjIso : Isometry j := isometry_id.prodMap hi
  have hj : IsInducing j := hjIso.isUniformInducing.isInducing
  let q' : C(ℂ, ℝ × Ambient) := ⟨j ∘ q ∘ e, hj.continuous.comp (hq.comp e.continuous)⟩
  let Wc := e ⁻¹' Vis
  have hWΩ : Wc ⊆ Ω := fun z hz ↦ (hFree (e z) hz).1
  have hWc : IsOpen Wc := hVis.preimage e.continuous
  have hWcne : Wc.Nonempty := hVisne.preimage e.surjective
  have hTubeMap : (fun w : Point ↦ S.tube (w, 0)) = stripMap v.map := by
    rw [roundGraphSpatialTube_center_eq_stripMap, hMap]
  have hFree' (z : ℂ) (hz : z ∈ Wc) : q' z ∈ interior (fam.support : Set (ℝ × Ambient)) ∧
      |z.re| ≤ R₀ ∧ Surjective (R (z.re, z.im)) := by
    let w := e z
    obtain ⟨hw, hFreeW, hVel, _⟩ := hFree w hz
    have hχ : fam.cutoff (w.2, ι (S.tube (w, 0))) ≠ 0 := by
      rw [congrFun hTubeMap w]
      exact (fam.cutoff_support (q w)).2 hFreeW
    have hBound : |w.1| ≤ R₀ := by
      by_contra! hFar
      exact hχ (hTail w (Ioo_subset_Icc_self hw) hFar.le)
    have hSurj := surjective_mixedStageAmbientParameterAction fam p₀ S w (by
      change _ - chordVectorField (fam.data p₀) w.2 _ ≠ 0
      rw [hTubeMap, congrFun hTubeMap w, chordVectorField]
      exact hVel)
    refine ⟨fam.coverage ⟨Ioo_subset_Icc_self hw, mem_range_self _⟩, hBound, ?_⟩
    change Surjective (R w)
    rw [hRead' w hw]
    intro y
    obtain ⟨b, hb⟩ := hSurj ((fam.cutoff (w.2, ι (S.tube (w, 0))))⁻¹ • y)
    refine ⟨b, ?_⟩
    rw [smul_apply, hb, smul_smul, mul_inv_cancel₀ hχ, one_smul]
  have hInj (z : ℂ) (hz : z ∈ Wc) : (𝓝 (q' z)).comap q' ≤ 𝓝 z := by
    change (𝓝 (j (q (e z)))).comap (j ∘ q ∘ e) ≤ 𝓝 z
    rw [← Filter.comap_comap, ← Filter.comap_comap, ← hj.nhds_eq_comap]
    exact (Filter.comap_mono (hFree (e z) hz).2.2.2).trans
      (e.toHomeomorph.isInducing.nhds_eq_comap z).symm.le
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) fam.radius
  let dθ := fderiv ℝ θ p₀
  have hdθ : Surjective dθ := surjective_fderiv_univBall fam.radius_pos p₀
  have hBc (b : Λ) : Bc b =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      R (z.re, z.im) (smoothAmbientHilbertMap fam.support (dθ b) (q' z)) := by
    have hmp := stripRealProd_measurePreserving.quasiMeasurePreserving
    filter_upwards [nativeComplexStripLpEquiv_ae 4 (dParam b), hmp.ae_eq_comp (hParam b),
      ae_restrict_mem openComplexStrip.isOpen.measurableSet] with z h₁ h₂ hz
    let w : Point := (z.re, z.im)
    change (Bc b) z = (dParam b) w at h₁
    change (dParam b) w = Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S fam.data p₀ b w
      at h₂
    rw [h₁, h₂, mixedStageRelativeParameterValue_eq_ambientAction fam p₀ S b w,
      show R (z.re, z.im) = _ from hRead' w (show w ∈ Floer.openStrip from hz)]
    rw [congrFun hTubeMap w, smul_apply]
    rfl
  have hOnto := surjective_stripWeightedUniversal_of_hilbertWindow Lc Bc hL δ hR₀
    (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJsq hTests
    fam.support q' R hR.continuousOn hRtail dθ hdθ hBc hWc hWcne hWΩ hFree' hInj
  intro f
  obtain ⟨b, hb⟩ := hOnto (c f)
  refine ⟨b, c.injective ?_⟩
  change c (L₀ b.1 + dParam b.2) = c f
  rw [map_add]
  exact hb

/-- **Package U.** `UniversalAtVisit` holds, with no further hypothesis. -/
theorem universalAtVisit (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    UniversalAtVisit G φ := by
  intro a U fam hU p₀ s i o v T δ S hTube hMap bg hJet W hW hg hf hBg hFred dParam hParam
    Vis hVis hVisne hFree
  exact surjective_mixedStageJoint_partials G φ a fam hU p₀ v T S hTube hMap bg hJet W hW hg hf
    hBg hFred dParam hParam hVis hVisne hFree

end JainFirst.Unconditional.StageRegularity
