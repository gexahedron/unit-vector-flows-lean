module

public import JainFirst.Native.StripAnalysis.DecayingMembership
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Native.BlockF2TraceBound

/-! A fixed ambient weighted jet separates the actual compactified maps. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {M A : Type} [MetricSpace M] [NormedAddCommGroup A] [NormedSpace ℝ A]

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict openStrip : Measure Point)

/-- The weighted ambient jet has a fixed common reference on the whole strip.
This is an external coordinate on compactified maps, independent of their
varying native tangent planes. -/
def ambientStripJet (i : M → A) (background : Point → A) (δ : ℝ)
    (u : C(Square, M)) : Point → A × A × A :=
  stripJet δ (fun z ↦ i (stripMap u z) - background z)

private theorem stripMap_continuous_all (u : C(Square, M)) : Continuous (stripMap u) :=
  u.continuous.comp
    ((Native.Slice.Block.continuous_stripParameter.comp continuous_fst).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))

private theorem compactified_eq_of_stripMap_eqOn {u v : C(Square, M)}
    (h : EqOn (stripMap u) (stripMap v) openStrip) : u = v := by
  have hclosed : EqOn (stripMap u) (stripMap v) closedStrip :=
    h.of_subset_closure (stripMap_continuous_all u).continuousOn
      (stripMap_continuous_all v).continuousOn (fun _ hz ↦ Ioo_subset_Icc_self hz)
      Native.Slice.Block.closedStrip_subset_closure
  have hc : (u.curry : ChordInterval → C(ChordInterval, M)) = v.curry := by
    apply Native.Slice.Block.denseRange_stripParameter.equalizer u.curry.continuous v.curry.continuous
    funext s
    apply ContinuousMap.ext
    intro t
    have he := hclosed (show (s, (t : ℝ)) ∈ closedStrip from t.property)
    change u (stripParameter s, t) = v (stripParameter s, t)
    change u (stripParameter s, chordParameter (t : ℝ)) =
      v (stripParameter s, chordParameter (t : ℝ)) at he
    rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at he
  ext p
  exact congrArg (fun F : ChordInterval → C(ChordInterval, M) ↦ F p.1 p.2) hc

/-- Equality of the genuine ambient weighted Lp jets determines the entire
actual compactified map, even at both ends. -/
theorem compactified_eq_of_ambientStripJet_toLp_eq (i : M → A) (hi : Injective i)
    (background : Point → A) (δ : ℝ) {u v : C(Square, M)}
    (hu : MemLp (ambientStripJet i background δ u) 4 μ)
    (hv : MemLp (ambientStripJet i background δ v) 4 μ)
    (h : hu.toLp _ = hv.toLp _) : u = v := by
  have h₁ := hu.coeFn_toLp
  rw [h] at h₁
  have hjet := h₁.symm.trans hv.coeFn_toLp
  have hae : stripMap u =ᵐ[μ] stripMap v := by
    filter_upwards [hjet] with z hz
    have he := congrArg Prod.fst hz
    change Real.exp (δ * |z.1|) • (i (stripMap u z) - background z) =
      Real.exp (δ * |z.1|) • (i (stripMap v z) - background z) at he
    have hs := sub_eq_zero.2 he
    rw [← smul_sub, smul_eq_zero] at hs
    apply hi
    simpa only [sub_add_cancel] using congrArg (fun x : A ↦ x + background z)
      (sub_eq_zero.1 (hs.resolve_left (Real.exp_ne_zero _)))
  exact compactified_eq_of_stripMap_eqOn
    (Measure.eqOn_open_of_ae_eq hae (isOpen_Ioo.preimage continuous_snd)
      (stripMap_continuous_all u).continuousOn (stripMap_continuous_all v).continuousOn)

/-- The fixed weighted jet carrier provides a second-countable topology on any
collection of actual maps with one common background and weight. -/
theorem secondCountableTopology_induced_ambientStripJet [FiniteDimensional ℝ A]
    {Z P : Type} [TopologicalSpace P] [SecondCountableTopology P] (parameter : Z → P)
    (i : M → A) (background : Point → A) (δ : ℝ) (u : Z → C(Square, M))
    (h : ∀ z, MemLp (ambientStripJet i background δ (u z)) 4 μ) :
    letI := TopologicalSpace.induced (fun z ↦ (parameter z, (h z).toLp _)) inferInstance
    SecondCountableTopology Z := by
  exact TopologicalSpace.secondCountableTopology_induced Z (P × Lp (A × A × A) 4 μ)
    (fun z ↦ (parameter z, (h z).toLp _))

/-- Nearness in the fixed weighted ambient carrier implies uniform nearness
on the actual closed strip. The common reference cancels in the estimate. -/
theorem exists_ambientStripJet_controls_closedStrip_values [FiniteDimensional ℝ A]
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : M → A) (background : Point → A) (u v : C(Square, M)),
      ContDiffOn ℝ 1 (fun z ↦ i (stripMap u z) - background z) closedStrip →
      ContDiffOn ℝ 1 (fun z ↦ i (stripMap v z) - background z) closedStrip →
      ∀ (hu : MemLp (ambientStripJet i background δ u) 4 μ)
        (hv : MemLp (ambientStripJet i background δ v) 4 μ), ∀ z ∈ closedStrip,
          ‖i (stripMap u z) - i (stripMap v z)‖ ≤ C * ‖hu.toLp _ - hv.toLp _‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_growingStrip_value_bound (E := A) δ hδ
  refine ⟨C, hC, fun i bg u v hu₀ hv₀ hu hv z hz ↦ ?_⟩
  let f (w : Point) := i (stripMap u w) - bg w
  let g (w : Point) := i (stripMap v w) - bg w
  let b := hu.toLp (ambientStripJet i bg δ u) - hv.toLp (ambientStripJet i bg δ v)
  have hjet : (b : Point → A × A × A) =ᵐ[μ] stripJet δ (f - g) := by
    filter_upwards [Lp.coeFn_sub (hu.toLp _) (hv.toLp _), hu.coeFn_toLp, hv.coeFn_toLp,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with w hw hwu hwv hwS
    have hw' : w ∈ closedStrip := Ioo_subset_Icc_self hwS
    have hD : fderivWithin ℝ (f - g) closedStrip w =
        fderivWithin ℝ f closedStrip w - fderivWithin ℝ g closedStrip w :=
      (((hu₀.differentiableOn one_ne_zero _ hw').hasFDerivWithinAt).sub
        ((hv₀.differentiableOn one_ne_zero _ hw').hasFDerivWithinAt)).fderivWithin
          (Native.Slice.Block.uniqueDiffOn_closedStrip w hw')
    rw [show (b : Point → A × A × A) w = _ from hw, Pi.sub_apply, hwu, hwv]
    change stripJet δ f w - stripJet δ g w = stripJet δ (f - g) w
    simp only [stripJet, hD, Pi.sub_apply, sub_apply, ← smul_sub, Prod.mk_sub_mk]
  have hb := hbound (f - g) b (hu₀.sub hv₀) hjet z hz
  change ‖(i (stripMap u z) - bg z) - (i (stripMap v z) - bg z)‖ ≤ _ at hb
  simpa only [sub_sub_sub_cancel_right] using hb

end JainFirst.Native.StripAnalysis
