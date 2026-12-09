module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHAbsoluteTubeGauge
import all JainFirst.Floer.StripDomain

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 NativeInterface.V2 ContinuationRemovable JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Construct one compact tube on the actual absolute inverse center of the
fixed finite neck. Retain it, the supplied frame and its actual native trace
planes at every admissible smaller radius. The physical tube is the literal
absolute gauge image; no coefficient family or tangent-family premise is
used here. -/
theorem exists_finiteH_fixedCompactRaw
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) (T : ℝ) (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output)
    (hLo : ∀ q, lower q = cobordismFixedBoundaryLower (profile W forward T q) K)
    (hHi : ∀ q, upper q = range j₁)
    (v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (hv₀ : ∀ s, v (s, chordStart) ∈ range j₀)
      (hv₁ : ∀ s, v (s, chordFinish) ∈ range j₁)
      (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix),
      ∀ r : ℝ, 0 < r → r ≤ C.radius →
        ∃ Raw : SpatialStripTube I (M := Target) δ
            (cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁),
          Raw.compactTube = C.tube ∧ Raw.radius = r ∧ Raw.map 0 = v ∧
          (∀ w a (h0 : (0 : Fibre) ∈ ball 0 Raw.radius),
            ((Raw.tube_frame w 0 h0).symm a : Fibre) =
              (F.frame (stripParameter w.1, chordParameter w.2) a : Fibre)) ∧
          let S := Raw.postcomposeContinuationGauge (finiteHAbsoluteTubeGauge W forward T τ hτ)
          S.map 0 = u.map ∧
          (∀ b t, S.map b (chordStart,t) = output t ∧ S.map b (chordFinish,t) = input t) ∧
          ∀ b ∈ S.region, ∀ s, S.map b (stripParameter s,chordStart) ∈ lower (stripParameter s) ∧
            S.map b (stripParameter s,chordFinish) ∈ upper (stripParameter s) := by
  let g := finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ
  have hPush := finiteHAbsoluteTubeGauge_recovers_center W forward T τ hτ u.map v hvRead
  have hLower (c : ChordInterval) (x : Target) :
      g.action (c,chordStart) x ∈ lower c ↔ x ∈ range j₀ := by
    rw [hLo c, hj₀]
    change planarGaugeMotion W (τ (c,chordStart)) x ∈ _ ↔ _
    have h : τ (c,chordStart) = compactClock forward T c := by
      rw [hτ]
      change (1 - 0) * compactClock forward T c = _
      rw [sub_zero, one_mul]
    rw [h]
    exact finiteNeck_planarGaugeMotion_lower_iff W forward T c x K
  have hUpper (c : ChordInterval) (x : Target) :
      g.action (c,chordFinish) x ∈ upper c ↔ x ∈ range j₁ := by
    rw [hHi c]
    change planarGaugeMotion W (τ (c,chordFinish)) x ∈ range j₁ ↔ x ∈ range j₁
    have h : τ (c,chordFinish) = 0 := by
      rw [hτ]
      change (1 - 1) * compactClock forward T c = 0
      rw [sub_self, zero_mul]
    rw [h, planarGaugeMotion_zero]
  have hv₀ (c : ChordInterval) : v (c,chordStart) ∈ range j₀ := by
    apply (hLower c (v (c,chordStart))).1
    rw [hPush (c,chordStart)]
    exact u.atLower c
  have hv₁ (c : ChordInterval) : v (c,chordFinish) ∈ range j₁ := by
    apply (hUpper c (v (c,chordFinish))).1
    rw [hPush (c,chordFinish)]
    exact u.atUpper c
  have hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) Floer.closedStrip :=
    (contMDiff_snd.comp_contMDiffOn (finiteNeckInverseGraph_smooth W forward T u.smooth)).congr
      (fun z hz ↦ hvRead hz)
  obtain ⟨C⟩ := exists_cobordismFixedBoundary_compactNativeTube incl j₀ j₁ v F.matrix
    F.frame F.matrix_eq hv₀ hv₁
  refine ⟨hv₀, hv₁, C, fun r hr hrC ↦ ?_⟩
  obtain ⟨Raw, hCompact, hRad, hZero, hFrame, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ v F.matrix F.frame
      F.matrix_eq hv₀ hv₁ hv F.matrix_smooth C r hr hrC δ hδ
  obtain ⟨hPhysZero, hPhysEnds⟩ :=
    finiteHAbsoluteTubeGauge_postcompose_faces W forward T τ hτ u.map v hvRead Raw hZero hEnds
  refine ⟨Raw, hCompact, hRad, hZero, hFrame, hPhysZero, ?_, ?_⟩
  · intro b t
    exact ⟨(hPhysEnds b t).1.trans (u.atOutput t), (hPhysEnds b t).2.trans (u.atInput t)⟩
  · intro b hb s
    have hSide := hSides b (by
      simpa only [SpatialStripTube.postcomposeContinuationGauge_region] using hb) s
    simp only [SpatialStripTube.postcomposeContinuationGauge_map_apply]
    exact ⟨(hLower (stripParameter s) _).2 hSide.1, (hUpper (stripParameter s) _).2 hSide.2⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_finiteH_fixedCompactRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_fixedCompactRaw

end JainFirst.Unconditional.ContinuationActualIndex
