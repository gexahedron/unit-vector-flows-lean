module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeReaders
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Native.SliceStationaryStrips

/-!
# Continuity of the original compactified native tube

The retained fixed readout already determines the entire compactified tube,
by density of the finite strip. Consequently continuity of the actual feature
maps and the actual bounded value readers implies continuity of the original
native maps for every completed regional state. This includes both full end
paths; no replacement tube or endpoint chart is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2 ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {Q B E H M Amb F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F}

/-- The literal fixed readout reads every fibre of the same compactified
tube, including the two complete chord faces. -/
theorem readout_compactTube {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (q : Square) {v : E} (hv : v ∈ ball (0 : E) A.radius) :
    A.readout (W.features q, v) = incl (W.tube.compactTube (q, v)) := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  have h₀ : Continuous (fun q : Square ↦ A.readout (W.features q, v)) :=
    A.readout_smooth.continuous.comp (W.features.continuous.prodMk continuous_const)
  have h₁ : Continuous (fun q : Square ↦ incl (W.tube.compactTube (q, v))) :=
    incl.isSmoothEmbedding.isEmbedding.continuous.comp
      (W.tube.compactTube_continuous.comp_continuous
        (continuous_id.prodMk continuous_const)
        (fun _ ↦ ⟨mem_univ _, by simpa only [W.tube_radius] using hv⟩))
  have hEq := he.equalizer h₀ h₁ (by
    funext p
    rcases p with ⟨s,t⟩
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have h := W.readout_tube (s,(t : ℝ)) t.property v hv
    rw [← W.tube.compactTube_pullback, ht] at h
    simpa only [stripMap, ht, e, Prod.map_apply, Function.comp_apply, id_eq] using h)
  exact congr_fun hEq q

/-- The same readout formula holds for all completed tube states. The
maintained compactified value construction always stays inside the radius. -/
theorem readout_nativeMap {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (x : StripW1p δ W.planes 4) (q : Square) :
    A.readout (W.features q, W.tube.compactValues x q) = incl (W.tube.map x q) :=
  readout_compactTube W q (by
    simpa only [W.tube_radius] using W.tube.compactValues_ball x q)

section CompactValues

variable {P₀ P₁ : Bool → ℝ → Submodule ℝ E}

omit [ProperSpace E] [IsManifold I ∞ M] in
/-- The actual compactified value difference is controlled by the original
bounded value reader, even across different genuine boundary trace spaces. -/
theorem dist_compactValues_le_dist_fullValues
    (T₀ : SpatialStripTube I (M := M) δ P₀)
    (T₁ : SpatialStripTube I (M := M) δ P₁)
    {u : StripW1p δ P₀ 4} {v : StripW1p δ P₁ 4}
    (hu : u ∈ T₀.region) (hv : v ∈ T₁.region) :
    dist (T₀.compactValues u) (T₁.compactValues v) ≤
      dist (T₀.fullBoundedValue u) (T₁.fullBoundedValue v) := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  let S : Set Square := {z | dist (T₀.compactValues u z) (T₁.compactValues v z) ≤
    dist (T₀.fullBoundedValue u) (T₁.fullBoundedValue v)}
  have hS : IsClosed S :=
    isClosed_le ((T₀.compactValues u).continuous.dist (T₁.compactValues v).continuous)
      continuous_const
  have hRange : range e ⊆ S := by
    rintro _ ⟨⟨s,t⟩,rfl⟩
    change dist (T₀.compactValues u (stripParameter s,t))
      (T₁.compactValues v (stripParameter s,t)) ≤ _
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have h₀ := T₀.compactValues_pullback u hu (s,(t : ℝ))
    have h₁ := T₁.compactValues_pullback v hv (s,(t : ℝ))
    rw [ht] at h₀ h₁
    rw [h₀,h₁]
    simpa only [T₀.fullBoundedValue_apply, T₁.fullBoundedValue_apply] using
      BoundedContinuousFunction.dist_coe_le_dist
        (f := T₀.fullBoundedValue u) (g := T₁.fullBoundedValue v) (s,(t : ℝ))
  exact (ContinuousMap.dist_le dist_nonneg).2
    (fun z ↦ closure_minimal hRange hS (he z))

end CompactValues

section Family

variable [TopologicalSpace Q] {centre : Q → C(Square, M)}
  (W : ∀ q : Q, FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))
  (g : ∀ q : Q, B →L[ℝ] StripW1p δ (W q).planes 4)

/-- Continuity of the exact native value readers gives continuity of their
compactifications, for every continuous regional family of completed states. -/
theorem continuous_familyCompactValues
    (hValue : Continuous (equationValueReader W g))
    {T : Type} [TopologicalSpace T]
    (parameter : T → Q) (hParameter : Continuous parameter)
    (x : T → B) (hx : Continuous x)
    (hRegion : ∀ t, g (parameter t) (x t) ∈ (W (parameter t)).tube.region) :
    Continuous (fun t ↦ (W (parameter t)).tube.compactValues
      (g (parameter t) (x t))) := by
  have hV : Continuous (fun t ↦ equationValueReader W g (parameter t) (x t)) :=
    (hValue.comp hParameter).clm_apply hx
  apply continuous_iff_continuousAt.2
  intro t
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun s ↦ dist_compactValues_le_dist_fullValues
      (W (parameter s)).tube (W (parameter t)).tube (hRegion s) (hRegion t))
    (tendsto_iff_dist_tendsto_zero.1 hV.continuousAt)

/-- The original compactified physical map is continuous in the native
compact-open topology. Both complete end paths and the two boundary tracks
are those of the retained section, for arbitrary completed regional states. -/
theorem continuous_familyNativeMap
    (hFeatures : Continuous (fun q ↦ (W q).features))
    (hValue : Continuous (equationValueReader W g))
    {T : Type} [TopologicalSpace T]
    (parameter : T → Q) (hParameter : Continuous parameter)
    (x : T → B) (hx : Continuous x)
    (hRegion : ∀ t, g (parameter t) (x t) ∈ (W (parameter t)).tube.region) :
    Continuous (fun t ↦ (W (parameter t)).tube.map (g (parameter t) (x t))) := by
  have hC := continuous_familyCompactValues W g hValue parameter hParameter x hx hRegion
  have hV : Continuous (fun p : T × Square ↦
      (W (parameter p.1)).tube.compactValues (g (parameter p.1) (x p.1)) p.2) :=
    continuous_eval.comp ((hC.comp continuous_fst).prodMk continuous_snd)
  have hF : Continuous (fun p : T × Square ↦ (W (parameter p.1)).features p.2) :=
    continuous_eval.comp (((hFeatures.comp hParameter).comp continuous_fst).prodMk continuous_snd)
  have hAmbient := A.readout_smooth.continuous.comp (hF.prodMk hV)
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply incl.isSmoothEmbedding.isEmbedding.isInducing.continuous_iff.2
  exact hAmbient.congr (fun p ↦ readout_nativeMap (W (parameter p.1))
    (g (parameter p.1) (x p.1)) p.2)

end Family

end JainFirst.Unconditional.ContinuationEquationContinuity
