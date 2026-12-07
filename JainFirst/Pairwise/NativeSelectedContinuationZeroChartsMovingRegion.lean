module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingJet
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube
public import JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-! The moving native-to-weighted implication in the original chart. The
auxiliary inverse shear only computes a coordinate; both the actual equation
and the returned map are in the unmodified physical comparison. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis NativeInterface.V2
open JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "q" => (fun z : Point ↦ (stripParameter (Prod.fst z), chordParameter (Prod.snd z)))

variable {D : Type} [Fintype D]
local notation "MoverTarget[" n "]" => CobordismFixedBoundaryAmbient (n → UnitSphere)
local notation "Target" => MoverTarget[D]
local notation "MoverModel[" n "]" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel n))
local notation "I" => MoverModel[D]
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Λ" => HilbertParameters

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ MoverModel[D] ∞ N₀ MoverTarget[D])
  (j₁ : SmoothEmbedding I₁ MoverModel[D] ∞ N₁ MoverTarget[D])
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
  (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
  {form : SmoothTwoForm MoverModel[D] MoverTarget[D]} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set MoverTarget[D]}

local notation "Lower" => (fun c ↦ cobordismFixedBoundaryLower (movingProfile W forward c) K₀)
local notation "Upper" => (fun _ : ChordInterval ↦ range j₁)

include hj₀ in
/-- Each sufficiently close actual prescribed-moving continuation solution is
the literal physical map of a zero, with the original parameter and weight.
Closeness is on the physical compactified map; no small Banach norm is assumed. -/
theorem exists_regionalZero_of_nearby_movingContinuation
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (family.data a₀) Lower Upper input output)
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u.map))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁
      (planarGaugePullbackCenter W forward u.map) F.matrix)
    (hv₀ : ∀ s, planarGaugePullbackCenter W forward u.map (s,chordStart) ∈ range j₀)
    (hv₁ : ∀ s, planarGaugePullbackCenter W forward u.map (s,chordFinish) ∈ range j₁)
    {δ A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hχ : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ cobordismFixedBoundaryFeature i
        (planarGaugePullbackCenter W forward u.map) F.matrix (q w)) Floer.closedStrip z‖ ≤ A₀)
    (Raw : SpatialStripTube I (M := Target) δ (cobordismFixedBoundaryTracePlanes j₀ j₁
      (planarGaugePullbackCenter W forward u.map) F.frame hv₀ hv₁))
    (hTube : Raw.compactTube = T.tube)
    (S : SpatialStripTube I (M := Target) δ (cobordismFixedBoundaryTracePlanes j₀ j₁
      (planarGaugePullbackCenter W forward u.map) F.frame hv₀ hv₁))
    (hGauge : S = Raw.postcomposeContinuationGauge (taperedContinuationTubeGauge W forward))
    (Ψ : StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁
      (planarGaugePullbackCenter W forward u.map) F.frame hv₀ hv₁) 4 × Λ → StripLp (E := Fibre) 4)
    (hCoreZero : ∀ x ∈ S.core, ∀ b : Λ, Ψ (x, b) = 0 ↔
      ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data b) (S.map x) z = 0)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ b (v : ContinuationStrip (family.data b) Lower Upper input output),
      ContinuationStripFullEndJets v δ) :
    ∀ r > (0 : ℝ), ∃ η > (0 : ℝ), ∀ b (v : ContinuationStrip (family.data b) Lower Upper input output),
      (∀ z ∈ Floer.closedStrip, ‖i (stripMap v.map z) - i (stripMap u.map z)‖ ≤ η) →
      ∃ x ∈ S.region, ‖S.fullBoundedValue x‖ < r ∧ S.map x = v.map ∧ Ψ (x, b) = 0 := by
  intro r hr
  let v₀ := planarGaugePullbackCenter W forward u.map
  obtain ⟨η, hη, _, _, hRecovery⟩ :=
    T.exists_nativeWeightedRecovery_variableRate F hv₀ hv₁ hA₀ F.matrix_smooth
      (planarGaugePullbackCenter_smooth W forward u.map u.smooth) hχ Raw hTube (min (r/2) (Raw.radius/2))
      (lt_min (half_pos hr) (half_pos Raw.radius_pos)) (min_le_right _ _)
  obtain ⟨B, hB, hPull⟩ := exists_planarGauge_pullback_firstJet_bound W forward u hEnd
  let ε := min 1 (η / B)
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hη hB)
  refine ⟨ε, hε, fun b v hNear ↦ ?_⟩
  let v₁ := planarGaugePullbackCenter W forward v.map
  let e : Point → A := fun z ↦ i (stripMap v.map z) - i (stripMap u.map z)
  let e' : Point → A := fun z ↦ i (stripMap v₁ z) - i (stripMap v₀ z)
  have hNear₁ : ∀ z ∈ Floer.closedStrip, ‖e z‖ ≤ 1 :=
    fun z hz ↦ (hNear z hz).trans (min_le_left _ _)
  have hPull' (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖e' z‖ ≤ B * ‖e z‖ ∧ ‖e' z‖ + ‖fderivWithin ℝ e' Floer.closedStrip z‖ ≤
        B * (‖e z‖ + ‖fderivWithin ℝ e Floer.closedStrip z‖) :=
    hPull v.map v.smooth hNear₁ z hz
  have hNear' (z : Point) (hz : z ∈ Floer.closedStrip) : ‖e' z‖ ≤ η := by
    refine (hPull' z hz).1.trans ?_
    have h := (le_div_iff₀ hB).1 ((hNear z hz).trans (min_le_right _ _))
    simpa only [mul_comm B] using h
  obtain ⟨rate, hRate, C, R₀, _, _, hDecay⟩ :=
    exists_sameChordContinuation_ambient_firstJetDecay u v hEnd (hAllEnd b v) hIn hOut i (i).contMDiff
  have hDecay' : ∀ z ∈ Floer.closedStrip, R₀ ≤ |z.1| →
      ‖e' z‖ + ‖fderivWithin ℝ e' Floer.closedStrip z‖ ≤ (B*C) * Real.exp (-(rate * |z.1|)) := by
    intro z hz hfar
    exact (hPull' z hz).2.trans ((mul_le_mul_of_nonneg_left (hDecay z hz hfar) hB.le).trans_eq
      (mul_assoc _ _ _).symm)
  have hSide (s : ℝ) : v₁ (q (s,0)) ∈ range j₀ ∧ v₁ (q (s,1)) ∈ range j₁ := by
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change v₁ (stripParameter s, chordParameter 0) ∈ range j₀ ∧
      v₁ (stripParameter s, chordParameter 1) ∈ range j₁
    rw [h₀, h₁, hj₀, show v₁ (stripParameter s, chordFinish) = v.map (stripParameter s, chordFinish)
      from planarGaugePullbackCenter_upper W forward v.map _]
    exact ⟨planarGaugePullbackCenter_lower W forward v.map _ K₀ (v.atLower _), v.atUpper _⟩
  obtain ⟨x, hx, ξ, hMap, hξ, hJet, hRead⟩ := hRecovery v₁
    (planarGaugePullbackCenter_smooth W forward v.map v.smooth) hSide hNear'
    ⟨rate, hRate, B*C, R₀, hDecay'⟩
  have hVal : ‖Raw.fullBoundedValue x‖ ≤ min (r/2) (Raw.radius / 2) := by
    apply (BoundedContinuousFunction.norm_le (le_min (half_pos hr).le (half_pos Raw.radius_pos).le)).2
    intro w
    rw [Raw.fullBoundedValue_apply, Raw.value_smooth ξ x hξ hJet]
    exact (mem_ball_zero_iff.mp (hRead _ (closedStripValuePoint w).property).1).le
  have hRV := hVal.trans_lt ((min_le_left _ _).trans_lt (by linarith : r/2 < r))
  have hV : ‖S.fullBoundedValue x‖ < r := by
    rw [hGauge]
    exact hRV
  have hcoreRaw : x ∈ Raw.core := by
    change x ∈ Raw.valueTube.region ∩ range (representedInclusion δ _)
    exact ⟨hx, ⟨⟨(ξ, x), hξ, hJet⟩, rfl⟩⟩
  have hRegion : x ∈ S.region := by simpa only [hGauge, SpatialStripTube.postcomposeContinuationGauge_region] using hx
  have hcore : x ∈ S.core := by simpa only [hGauge, SpatialStripTube.postcomposeContinuationGauge_core] using hcoreRaw
  have hMap' : S.map x = v.map := by
    apply ContinuousMap.ext
    intro p
    rw [hGauge, SpatialStripTube.postcomposeContinuationGauge_map_apply, hMap]
    exact planarGaugePullbackCenter_push W forward v.map p
  refine ⟨x, hRegion, hV, hMap', (hCoreZero x hcore b).2 fun z hz ↦ ?_⟩
  rw [hMap']
  exact v.equation z hz

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
