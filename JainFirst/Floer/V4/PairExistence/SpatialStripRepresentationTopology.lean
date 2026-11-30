module

public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Forward topology of the exact representation by native strips

For an exact zero-to-strip representation, the native target topology
comes from its actual compactified map. Restriction at a nonstationary
central strip gives a continuous injective map on genuine regional zeros.
-/

public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "W" => StripW1p δ planes 4

variable (T : SpatialStripTube I (M := M) δ planes)

private theorem nativeStrip_map_injective {σ : SmoothTwoForm I M}
    {A : StripData σ} {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} :
    Injective (fun w : Floer.Strip A input output ↦ w.map) := by
  intro u v h
  cases u
  cases v
  cases h
  rfl

/-- An actual map-preserving native representation of section zeros gives
a continuous injective representation by nonstationary strips near the
centre, in the literal compact-open-induced native topology. -/
theorem exists_continuous_injective_nonstationary_representation
    [CompleteSpace E] (hδ : 0 ≤ δ) {σ : SmoothTwoForm I M}
    {A : StripData σ} {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
    (u : Floer.Strip A input output) (hu : u.Nonstationary) (hmap : T.map 0 = u.map)
    (sectionMap : W → StripLp (E := E) 4) (hzero : sectionMap 0 = 0)
    (hRep : ∀ b ∈ T.region, sectionMap b = 0 →
      ∃ w : Floer.Strip A input output, w.map = T.map b) :
    ∃ U : Set W, IsOpen U ∧ (0 : W) ∈ U ∧ U ⊆ T.region ∧
      ∃ r : {b : W // b ∈ U ∧ sectionMap b = 0} →
          {w : Floer.Strip A input output // w.Nonstationary},
        Continuous r ∧ Injective r ∧ (∀ b, (r b).val.map = T.map b.val) ∧
          ∃ b, b.val = 0 ∧ (r b).val = u := by
  obtain ⟨U, hU, h0, hSub, hNon⟩ := T.exists_open_region_map_nonstationary_of_strip u hu hmap
  let Z := {b : W // b ∈ U ∧ sectionMap b = 0}
  let S := Floer.Strip A input output
  let r₀ (b : Z) : S := (hRep b.val (hSub b.property.1) b.property.2).choose
  have hrMap (b : Z) : (r₀ b).map = T.map b.val :=
    (hRep b.val (hSub b.property.1) b.property.2).choose_spec
  have hrNon (b : Z) : (r₀ b).Nonstationary := by
    change ∃ (s s' : ℝ) (t : ChordInterval),
      (r₀ b).map (stripParameter s, t) ≠ (r₀ b).map (stripParameter s', t)
    rw [hrMap]
    exact hNon b.val b.property.1
  let r : Z → {w : S // w.Nonstationary} := fun b ↦ ⟨r₀ b, hrNon b⟩
  have hr₀ : Continuous r₀ := by
    apply continuous_induced_rng.2
    change Continuous (fun b : Z ↦ (r₀ b).map)
    have hComp : Continuous (fun b : Z ↦ T.map b.val) :=
      T.continuousOn_map.comp_continuous continuous_subtype_val
        (fun b ↦ hSub b.property.1)
    exact hComp.congr (fun b ↦ (hrMap b).symm)
  refine ⟨U, hU, h0, hSub, r, hr₀.subtype_mk hrNon, ?_, hrMap, ?_⟩
  · intro b c h
    apply Subtype.ext
    apply T.injOn_map hδ (hSub b.property.1) (hSub c.property.1)
    exact (hrMap b).symm.trans ((congrArg
      (fun w : {w : S // w.Nonstationary} ↦ w.val.map) h).trans (hrMap c))
  · let b₀ : Z := ⟨0, h0, hzero⟩
    exact ⟨b₀, rfl, nativeStrip_map_injective ((hrMap b₀).trans hmap)⟩

end JainFirst.NativeInterface.V2.SpatialStripTube

