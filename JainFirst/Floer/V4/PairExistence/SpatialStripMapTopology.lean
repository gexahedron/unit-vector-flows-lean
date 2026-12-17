module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
public import JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip
import all JainFirst.Native.SliceStationaryStrips
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Topology of the actual compactified spatial tube

The compactified coordinate reader is Lipschitz on the native region, and
pointwise fibre injectivity recovers the entire Sobolev state. An actual
nonstationarity witness persists on an open full-state neighbourhood.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "W" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)

private theorem compactValues_eval_finite {b : W} (hb : b ∈ T.region)
    (s : ℝ) (t : ChordInterval) :
    T.compactValues b (stripParameter s, t) = T.value b ⟨(s, (t : ℝ)), t.property⟩ := by
  have h := T.compactValues_pullback b hb (s, (t : ℝ))
  have ht : chordParameter (t : ℝ) = t :=
    Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
  have hz : closedStripValuePoint (s, (t : ℝ)) = ⟨(s, (t : ℝ)), t.property⟩ :=
    Subtype.ext (closedStripValuePoint_coe t.property)
  change T.compactValues b (stripParameter s, chordParameter (t : ℝ)) = _ at h
  rwa [ht, hz] at h

/-- The genuine compactified reader preserves the uniform control of
differences of the original vanishing coordinate representatives. -/
theorem dist_compactValues_le {b c : W} (hb : b ∈ T.region) (hc : c ∈ T.region) :
    dist (T.compactValues b) (T.compactValues c) ≤ ‖T.value (b - c)‖ := by
  obtain ⟨F, hF, _, _, hBound⟩ := exists_stripValueCompactification (T.value (b - c))
  let f : C(Square, E) := T.compactValues b - T.compactValues c
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  have hread : (f : Square → E) ∘ e = (F : Square → E) ∘ e := by
    funext x
    rcases x with ⟨s, t⟩
    change T.compactValues b (stripParameter s, t) - T.compactValues c (stripParameter s, t) =
      F (stripParameter s, t)
    rw [T.compactValues_eval_finite hb, T.compactValues_eval_finite hc, hF, map_sub, sub_apply]
  have hdiff : (f : Square → E) = F := he.equalizer f.continuous F.continuous hread
  refine (ContinuousMap.dist_le (norm_nonneg _)).2 fun z ↦ ?_
  rw [dist_eq_norm]
  have hz := congrFun hdiff z
  change T.compactValues b z - T.compactValues c z = F z at hz
  rw [hz]
  exact hBound z

/-- The actual compactified coordinate reader is Lipschitz for the
original Banach norm and the sup norm on the compactified square. -/
theorem lipschitzOnWith_compactValues :
    LipschitzOnWith ‖T.value‖₊ T.compactValues T.region := by
  apply LipschitzOnWith.of_dist_le_mul
  intro b hb c hc
  refine (T.dist_compactValues_le hb hc).trans ?_
  change ‖T.value (b - c)‖ ≤ ‖T.value‖ * dist b c
  rw [dist_eq_norm]
  exact T.value.le_opNorm (b - c)

/-- The same actual tube map used by the native section is continuous in
the compact-open topology on its native regional source. -/
theorem continuousOn_map : ContinuousOn T.map T.region := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  let U : Set (W × Square) := T.region ×ˢ univ
  have hC : ContinuousOn (fun z : W × Square ↦ T.compactValues z.1) U :=
    T.lipschitzOnWith_compactValues.continuousOn.comp continuous_fst.continuousOn
      (fun _ hz ↦ hz.1)
  have hEval : Continuous (fun z : C(Square, E) × Square ↦ z.1 z.2) := continuous_eval
  have hVal : ContinuousOn (fun z : W × Square ↦ T.compactValues z.1 z.2) U :=
    hEval.comp_continuousOn (hC.prodMk continuous_snd.continuousOn)
  have hMaps : MapsTo (fun z : W × Square ↦ (z.2, T.compactValues z.1 z.2)) U
      (univ ×ˢ ball (0 : E) T.radius) := fun z _ ↦ ⟨mem_univ _, T.compactValues_ball z.1 z.2⟩
  exact T.compactTube_continuous.comp (continuous_snd.continuousOn.prodMk hVal) hMaps

/-- The continuous reader determines every raw completed jet, by the
maintained injective Sobolev value map on the same weight and planes. -/
theorem value_injective [CompleteSpace E] (hδ : 0 ≤ δ) : Injective T.value := by
  intro b c hval
  have hbc (w : Point) : T.fullBoundedValue b w = T.fullBoundedValue c w := by
    rw [T.fullBoundedValue_apply, T.fullBoundedValue_apply, hval]
  have hbc' : (T.fullBoundedValue b : Point → E) =ᵐ[ν] T.fullBoundedValue c :=
    Eventually.of_forall hbc
  apply stripSobolevValue_injective δ hδ planes 4
  apply Lp.ext
  exact ((stripSobolevValue_ae δ hδ planes 4 b).trans (T.fullBoundedValue_ae b).symm).trans
    (hbc'.trans
      ((T.fullBoundedValue_ae c).trans (stripSobolevValue_ae δ hδ planes 4 c).symm))

/-- The literal moving tube map is injective on the native full-state
region for a nonnegative growing weight. -/
theorem injOn_map [CompleteSpace E] (hδ : 0 ≤ δ) : InjOn T.map T.region := by
  intro b hb c hc hmap
  apply T.value_injective hδ
  apply ZeroAtInftyContinuousMap.ext
  intro w
  have he : stripMap (T.map b) w.val = stripMap (T.map c) w.val :=
    congrArg (fun q : C(Square, M) ↦ stripMap q w.val) hmap
  rw [T.stripMap_eq_tube hb w.property, T.stripMap_eq_tube hc w.property] at he
  exact T.tube_injective w.val (T.value_ball hb w) (T.value_ball hc w) he

/-- A prescribed pair of distinct compactified evaluations gives an open
set in the native full-state region. -/
theorem isOpen_region_map_evaluation_ne (p q : Square) :
    IsOpen {b : W | b ∈ T.region ∧ T.map b p ≠ T.map b q} :=
  T.continuousOn_map.isOpen_inter_preimage T.region_isOpen
    (isOpen_ne_fun (continuous_eval_const p) (continuous_eval_const q))

variable [IsManifold I ∞ M]

/-- Every state in an open neighbourhood of a nonstationary reference map
retains a longitudinal nonstationarity witness. -/
theorem exists_open_region_map_nonstationary_of_strip {σ : SmoothTwoForm I M}
    {A : StripData σ} {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
    (u : Floer.Strip A input output) (hu : u.Nonstationary) (hmap : T.map 0 = u.map) :
    ∃ U : Set W, IsOpen U ∧ (0 : W) ∈ U ∧ U ⊆ T.region ∧
      ∀ b ∈ U, ∃ (s s' : ℝ) (t : ChordInterval),
        T.map b (stripParameter s, t) ≠ T.map b (stripParameter s', t) := by
  obtain ⟨s, s', t, ht⟩ := hu
  let U : Set W := {b | b ∈ T.region ∧ T.map b (stripParameter s, t) ≠ T.map b (stripParameter s', t)}
  refine ⟨U, T.isOpen_region_map_evaluation_ne _ _, ⟨T.zero_mem_region, ?_⟩,
    fun _ hb ↦ hb.1, fun _ hb ↦ ⟨s, s', t, hb.2⟩⟩
  rwa [hmap]

end JainFirst.NativeInterface.V2.SpatialStripTube

