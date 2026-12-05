module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.AmbientAction
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.Section
public import JainFirst.Unconditional.StageRegularity.Joint.Coefficients
public import JainFirst.Unconditional.StagePerturbation.ConsumerFit
public import JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCutoffTails
public import JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.StripComplexRealization
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.Strip

/-!
# Package U', part 2: universal surjectivity at a visit over an `ActiveHeightFamily` (agent `fja`)

Re-typing of `StageRegularity/Universal/AtVisit.lean` (package U) and of
`StagePerturbation.exists_heightStagePerturbation_cutoffWindow` (`StagePerturbation/ConsumerFit.lean:111`) from
`HeightStagePerturbation` to `ActiveHeightFamily` (statement `ActiveUniversalAtVisit`,
`FalseEnd/Interfaces.lean:258`):

* `Centres.exists_cutoffWindow` — copy of `exists_heightStagePerturbation_cutoffWindow` (uses `cutoff_support`,
  `sameHamiltonian` through `Centres.chordEquiv`, and `FrozenCollars`);
* `Centres.surjective_joint_partials` — copy of `surjective_mixedStageJoint_partials` (`AtVisit.lean:75`). The
  **only** change of mathematics: at a visit the cutoff is nonzero (`cutoff_support`, line 160 of the original), so
  the ambient point lies in the interior of the support by `fam.active_support` at that nonzero cutoff, instead of
  by the global `fam.coverage` (line 168 of the original);
* `activeUniversalAtVisit : ActiveUniversalAtVisit G φ` — copy of `universalAtVisit` (`AtVisit.lean:207`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block.F3
open JainFirst.Unconditional.StagePerturbation JainFirst.Unconditional.StageRegularity JainFirst.UREG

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

/-- Copy of `exists_heightStagePerturbation_cutoffWindow`: the family's cutoff vanishes on both longitudinal tails
of the centre of every spatial strip tube of a strip of a family datum, uniformly in the closed transverse
interval. -/
theorem Centres.exists_cutoffWindow (G : Graph V E) {a : Dart E → Vec3} {U : Set Pt}
    (hU : FrozenCollars G a U) (fam : ActiveHeightFamily a U) (p : HilbertParameters)
    {s : Finset E} {input output : mixedStageChord G (fam.data p) s} {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Pt) δ planes)
    (u : Strip (fam.data p) input output) (hmap : SpatialStripTube.map S 0 = u.map) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ w ∈ Floer.closedStrip, T ≤ |w.1| →
      fam.cutoff (w.2, sphereProductInclusion (Dart E) (S.tube (w, 0))) = 0 := by
  obtain ⟨N, hN, hChords, hOff⟩ := exists_heightStagePerturbation_frozenOpenChords G hU
  have hChord (g : mixedStageChord G (fam.data p) s) (t : ChordInterval) :
      ((t : ℝ), g.val t) ∈ N :=
    hChords s ((Centres.chordEquiv G fam p s).symm g) t
  have hEnd (t : ChordInterval) :
      ((t : ℝ), S.map 0 (chordStart, t)) ∈ N ∧ ((t : ℝ), S.map 0 (chordFinish, t)) ∈ N := by
    rw [hmap, u.atOutput, u.atInput]
    exact ⟨hChord output t, hChord input t⟩
  obtain ⟨T, r, hT, hr, hTail⟩ := exists_spatialStripTube_uniformEndWindow S hN hEnd
  refine ⟨T, hT, fun w hw hTw ↦ ?_⟩
  have h0 := hTail 0 S.zero_mem_region (by simpa using hr) w hw hTw
  have hCentre := congrFun (roundGraphSpatialTube_center_eq_stripMap S) w
  change S.tube (w, 0) = stripMap (S.map 0) w at hCentre
  rw [hCentre]
  by_contra hχ
  exact hOff _ h0 ((fam.cutoff_support _).1 hχ)

/-- Copy of `surjective_mixedStageJoint_partials` (**universal surjectivity at a visit**) over an
`ActiveHeightFamily`. At a strip `v` of the family datum `fam.data p₀` (any stage), in a centred tube `S` of the
compatible core of `v` with the true jet background, a Fredholm state linearization and a parameter derivative
`dParam` given by the weighted parameter value, an open nonempty set of visits makes the combined derivative
`(state partial) ⊕ dParam` onto. At a visit the cutoff is nonzero, so the tube point lies in the interior of the
family's support by `fam.active_support`. -/
theorem Centres.surjective_joint_partials (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U) (hU : FrozenCollars G a U)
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
  obtain ⟨R, hR, hRead⟩ := Centres.exists_cutoffAmbientParameterAction G φ fam p₀ u T S hTube
    hDomain
  have hRead' (w : Point) (hw : w ∈ Floer.openStrip) : R w =
      fam.cutoff (w.2, ι (S.tube (w, 0))) • Centres.ambientParameterAction fam p₀ S w :=
    hRead hw
  obtain ⟨R₀, hR₀, hTail⟩ := Centres.exists_cutoffWindow G hU fam p₀ S v hMap
  have hRtail (w : Point) (hw : w ∈ Floer.openStrip) (hRw : R₀ ≤ |w.1|) : R w = 0 := by
    rw [hRead' w hw, hTail w (Ioo_subset_Icc_self hw) hRw]
    exact zero_smul ℝ (Centres.ambientParameterAction fam p₀ S w)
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
    have hχ' : fam.cutoff ((q w).1, ι (q w).2) ≠ 0 := (fam.cutoff_support (q w)).2 hFreeW
    have hχ : fam.cutoff (w.2, ι (S.tube (w, 0))) ≠ 0 := by
      rw [congrFun hTubeMap w]
      exact hχ'
    have hBound : |w.1| ≤ R₀ := by
      by_contra! hFar
      exact hχ (hTail w (Ioo_subset_Icc_self hw) hFar.le)
    have hSurj := Centres.surjective_ambientParameterAction fam p₀ S w (by
      change _ - chordVectorField (fam.data p₀) w.2 _ ≠ 0
      rw [hTubeMap, congrFun hTubeMap w, chordVectorField]
      exact hVel)
    refine ⟨fam.active_support (q w) hχ', hBound, ?_⟩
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
    rw [h₁, h₂, Centres.relativeParameterValue_eq_ambientAction fam p₀ S b w,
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

/-- **Package U'.** `ActiveUniversalAtVisit` holds, with no further hypothesis (copy of `universalAtVisit`,
`StageRegularity/Universal/AtVisit.lean:207`). -/
theorem activeUniversalAtVisit (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ActiveUniversalAtVisit G φ := by
  intro a U fam hU p₀ s i o v T δ S hTube hMap bg hJet W hW hg hf hBg hFred dParam hParam
    Vis hVis hVisne hFree
  exact Centres.surjective_joint_partials G φ a fam hU p₀ v T S hTube hMap bg hJet W hW hg hf
    hBg hFred dParam hParam hVis hVisne hFree

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
