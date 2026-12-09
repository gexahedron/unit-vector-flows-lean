module

public import JainFirst.Unconditional.Polygon.Torus.StripDecay
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain

/-!
# The decaying dart frames of a torus strip (gate2-torus2, packages G5 + G6)

`exists_dartDecayingFrame`: for a strip of a torus pair, a spatial chart datum (the data of
`SpatialChartAt`) and a dart `d`, if `‖∂ₛua‖ ≤ C e^{-κ|s|}` on the open strip with `κ` above the
weight, then `(sFrame d, tFrame d)` is a `DecayingFrame` of the literal spatial linearization.
The Gram read and the ambient structure are bounded along the strip (compactness of the
compactified square, `exists_bound_tubeRead`, `exists_bound_heightJ_strip`).
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "P" => (D → UnitSphere)
local notation "Jets" => RoundGraphSpatialJetFeatures E

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)
  (T : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))

theorem exists_bound_tubeRead : ∃ K : ℝ, ∀ z : Point, ‖tubeRead G φ u T z‖ ≤ K := by
  let v := HeightGraphStripMap.ofStrip G X Y u
  let F : ChordInterval × ChordInterval → (Ambient →L[ℝ] Fibre) := fun q ↦
    roundGraphSpatialRead G φ v (roundGraphSpatialFeatures G φ v T q, 0)
  have hmem (q : ChordInterval × ChordInterval) :
      (roundGraphSpatialFeatures G φ v T q, (0 : Fibre)) ∈ roundGraphSpatialCoefficientDomain G φ v := by
    refine ⟨roundGraphSpatialFiberDerivative_center_injective G φ v T q, ?_⟩
    rw [congrFun (roundGraphSpatialAmbient_eq_compactTube G φ v T q) 0]
    exact sphereProductInclusion_mem_ambientOpen D _
  have hF : Continuous F := by
    have hc : Continuous (fun q ↦ (roundGraphSpatialFeatures G φ v T q, (0 : Fibre))) :=
      (roundGraphSpatialFeatures G φ v T).continuous.prodMk continuous_const
    exact (contDiffOn_roundGraphSpatialRead G φ v).continuousOn.comp_continuous hc hmem
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨K, fun z ↦ hK _ (mem_univ _)⟩

theorem exists_bound_heightJ_strip :
    ∃ K : ℝ, ∀ z : Point, ‖heightJ G φ X Y (stripAmbient u.map z)‖ ≤ K := by
  let F : ChordInterval × ChordInterval → (Ambient →L[ℝ] Ambient) := fun q ↦
    heightJ G φ X Y (sphereProductInclusion D (u.map q))
  have hF : Continuous F := by
    have hc : Continuous (fun q ↦ sphereProductInclusion D (u.map q)) :=
      (continuous_pi fun d ↦ continuous_subtype_val.comp ((continuous_apply d).comp
        u.map.continuous))
    exact (contDiffOn_heightJ G φ X Y).continuousOn.comp_continuous hc
      (fun q ↦ sphereProductInclusion_mem_ambientOpen D _)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨K, fun z ↦ hK _ (mem_univ _)⟩

omit [Fintype E] in
theorem norm_dartProj_le [Fintype D] (d : D) (y : Ambient) : ‖dartProj d y‖ ≤ ‖y‖ := by
  classical
  rw [dartProj_eq_single, Pi.norm_single]
  exact norm_le_pi_norm y d

private theorem openStrip_measurable : MeasurableSet (openStrip : Set Point) :=
  (isOpen_Ioo.preimage continuous_snd).measurableSet

private theorem closedStrip_mem_nhds₇ {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

variable {δ : ℝ}

/-- **The decaying dart frame.** -/
theorem exists_dartDecayingFrame (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus)
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip,
      b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z)
    (S : SpatialStripTube Iₛ (M := P) δ
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure) (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure) (U ×ˢ ball (0 : Fibre) S.radius))
    (hBg : b ∈ boundedCompositionDomain U)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map)
    (hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈
          roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T side s ↔
        (NativeInterface.V2.graphBranes G φ (V2.decoration (if side then Y else X))).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x)
    (d : D) {rate C : ℝ} (hrate : δ < rate)
    (hdecay : ∀ z ∈ openStrip,
      ‖fderiv ℝ (stripAmbient u.map) z (1, 0)‖ ≤ C * Real.exp (-rate * |z.1|)) :
    ∃ F : DecayingFrame (S.spatialLinearization b U hU _ _ hG hF),
      F.σ = sFrame G φ u T d ∧ F.τ = tFrame G φ u T d := by
  obtain ⟨KR, hKR⟩ := exists_bound_tubeRead G φ u T
  obtain ⟨KJ, hKJ⟩ := exists_bound_heightJ_strip G φ u
  have hKR0 : 0 ≤ KR := (norm_nonneg _).trans (hKR 0)
  have hKJ0 : 0 ≤ KJ := (norm_nonneg _).trans (hKJ 0)
  have hmeas (f : Point → Fibre) (hf : ContDiffOn ℝ ∞ f closedStrip) :
      AEStronglyMeasurable f μStrip :=
    (hf.continuousOn.mono (fun _ h ↦ Ioo_subset_Icc_self h)).aestronglyMeasurable
      openStrip_measurable
  refine ⟨{
    σ := sFrame G φ u T d
    τ := tFrame G φ u T d
    measurable_σ := hmeas _ (contDiffOn_sFrame G φ u T d)
    measurable_τ := hmeas _ (contDiffOn_tFrame G φ u T d)
    rate := rate
    const := KR * C + KR * (KJ * C)
    weight_lt_rate := hrate
    bound := ?_
    realized := frameRealized_dartFrame G φ u T hX hY b hJet S U hU hG hF hBg hTube hMap
      hTrace d }, rfl, rfl⟩
  filter_upwards [ae_restrict_mem openStrip_measurable] with z hz
  have hN := closedStrip_mem_nhds₇ hz
  have hdz := hdecay z hz
  have he := Real.exp_pos (-rate * |z.1|)
  have h1 : ‖sFrame G φ u T d z‖ ≤ KR * (C * Real.exp (-rate * |z.1|)) := by
    unfold sFrame
    rw [fderivWithin_of_mem_nhds hN]
    calc _ ≤ ‖tubeRead G φ u T z‖ * ‖dartProj d (fderiv ℝ (stripAmbient u.map) z (1, 0))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ KR * ‖fderiv ℝ (stripAmbient u.map) z (1, 0)‖ :=
          mul_le_mul (hKR z) (norm_dartProj_le d _) (norm_nonneg _) hKR0
      _ ≤ _ := mul_le_mul_of_nonneg_left hdz hKR0
  have h2 : ‖tFrame G φ u T d z‖ ≤ KR * (KJ * (C * Real.exp (-rate * |z.1|))) := by
    unfold tFrame
    rw [fderivWithin_of_mem_nhds hN, ← heightJ_stripAmbient_s G φ u hz]
    calc _ ≤ ‖tubeRead G φ u T z‖ * ‖dartProj d (heightJ G φ X Y (stripAmbient u.map z)
            (fderiv ℝ (stripAmbient u.map) z (1, 0)))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ KR * ‖heightJ G φ X Y (stripAmbient u.map z) (fderiv ℝ (stripAmbient u.map) z (1, 0))‖ :=
          mul_le_mul (hKR z) (norm_dartProj_le d _) (norm_nonneg _) hKR0
      _ ≤ KR * (KJ * ‖fderiv ℝ (stripAmbient u.map) z (1, 0)‖) := by
          apply mul_le_mul_of_nonneg_left _ hKR0
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hKJ z) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdz hKJ0) hKR0
  calc ‖sFrame G φ u T d z‖ + ‖tFrame G φ u T d z‖ ≤
      KR * (C * Real.exp (-rate * |z.1|)) + KR * (KJ * (C * Real.exp (-rate * |z.1|))) :=
        add_le_add h1 h2
    _ = (KR * C + KR * (KJ * C)) * Real.exp (-rate * |z.1|) := by ring

end JainFirst.Unconditional.Polygon.Torus
