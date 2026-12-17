module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardResidualTransport
public import JainFirst.Floer.CompactStripShift

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the compactified coordinate representative of the
**same** corrected state after transporting its source, including both
genuine ends. The same compactified value map is identified by its
physical finite restrictions; no independent correction is chosen. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance forwardCompactValuesFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M α : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [TopologicalSpace α] {a₀ : α} {P : α → Bool → ℝ → Submodule ℝ E} {δ : ℝ}

local notation "Source" p:max => (StripW1p δ (P p) 4)

private theorem denseRange_cylindrical_stripParameter : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

/-- The weighted gauge value is the exact original finite pullback all
the way up to the boundary lines (not merely an L4 representative). -/
theorem eqOn_cylindrical_compactValues_pullback_gauge
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (T₀ : SpatialStripTube I (M := M) δ (P a₀)) (p : G.neighborhood)
    (T : SpatialStripTube I (M := M) δ (P p.val)) (x : Source a₀)
    (hx : (G.gauge p).sourceEquiv δ hδ 4 x ∈ T.region) :
    EqOn (fun z : Point ↦ T.compactValues ((G.gauge p).sourceEquiv δ hδ 4 x)
      (stripParameter z.1,chordParameter z.2)) (valueReader G T₀ p x) closedStrip := by
  let y := (G.gauge p).sourceEquiv δ hδ 4 x
  have ha := valueReader_ae G T₀ hδ p T x
  have he : EqOn (T.fullBoundedValue y) (valueReader G T₀ p x) openStrip :=
    Measure.eqOn_open_of_ae_eq ha (isOpen_Ioo.preimage continuous_snd)
      (T.fullBoundedValue y).continuous.continuousOn (valueReader G T₀ p x).continuous.continuousOn
  have hClosed : (closedStrip : Set Point) ⊆ closure openStrip := by
    intro z hz
    have hc := (isOpenMap_snd (X := ℝ) (Y := ℝ)).preimage_closure_eq_closure_preimage
      continuous_snd (Ioo (0 : ℝ) 1)
    change z ∈ closure (Prod.snd ⁻¹' Ioo (0 : ℝ) 1)
    rw [← hc,closure_Ioo zero_ne_one]
    exact hz
  have hExtend := he.of_subset_closure (T.fullBoundedValue y).continuous.continuousOn
    (valueReader G T₀ p x).continuous.continuousOn
    (show (openStrip : Set Point) ⊆ closedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz) hClosed
  intro z hz
  exact (T.compactValues_pullback y hx z).trans (hExtend hz)

/-- For actual states in their fixed-radius regions, the supremum
distance between their compactified coordinate maps is bounded by the
supremum distance of their gauge values. Density transfers the bound
to the end faces without cutting off the actual coordinates. -/
theorem dist_cylindrical_compactValues_le_gaugeValue
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (T₀ : SpatialStripTube I (M := M) δ (P a₀)) (p q : G.neighborhood)
    (Tp : SpatialStripTube I (M := M) δ (P p.val)) (Tq : SpatialStripTube I (M := M) δ (P q.val))
    (x y : Source a₀) (hx : (G.gauge p).sourceEquiv δ hδ 4 x ∈ Tp.region)
    (hy : (G.gauge q).sourceEquiv δ hδ 4 y ∈ Tq.region) :
    dist (Tp.compactValues ((G.gauge p).sourceEquiv δ hδ 4 x))
      (Tq.compactValues ((G.gauge q).sourceEquiv δ hδ 4 y)) ≤
      dist (valueReader G T₀ p x) (valueReader G T₀ q y) := by
  let cp := Tp.compactValues ((G.gauge p).sourceEquiv δ hδ 4 x)
  let cq := Tq.compactValues ((G.gauge q).sourceEquiv δ hδ 4 y)
  let η := dist (valueReader G T₀ p x) (valueReader G T₀ q y)
  apply (ContinuousMap.dist_le (C := η) dist_nonneg).2

  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have hd : DenseRange e := denseRange_cylindrical_stripParameter.prodMap denseRange_id
  have hClosed : IsClosed {z : Square | dist (cp z) (cq z) ≤ η} :=
    isClosed_le (cp.continuous.dist cq.continuous) continuous_const
  intro w
  apply closure_minimal _ hClosed (hd w)
  rintro z ⟨⟨s,t⟩,rfl⟩
  have hTime : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have hp := (eqOn_cylindrical_compactValues_pullback_gauge G hδ T₀ p Tp x hx)
    (x := (s,(t : ℝ))) t.property
  have hq := (eqOn_cylindrical_compactValues_pullback_gauge G hδ T₀ q Tq y hy)
    (x := (s,(t : ℝ))) t.property
  change dist (cp (stripParameter s,t)) (cq (stripParameter s,t)) ≤ η
  change cp (stripParameter s,chordParameter (t : ℝ)) = valueReader G T₀ p x (s,(t : ℝ)) at hp
  change cq (stripParameter s,chordParameter (t : ℝ)) = valueReader G T₀ q y (s,(t : ℝ)) at hq
  rw [← hTime,hp,hq]
  exact BoundedContinuousFunction.dist_coe_le_dist (s,(t : ℝ))

/-- Once an actual corrected state is continuous in the exact source
gauge, its original compactified values are continuous in the supremum
norm; this is the same coordinate representative fed to the physical
displaced tube. -/
theorem continuousAt_cylindrical_compactValues_of_gauge
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (T₀ : SpatialStripTube I (M := M) δ (P a₀))
    (T : ∀ p : G.neighborhood, SpatialStripTube I (M := M) δ (P p.val))
    (x : G.neighborhood → Source a₀) (q : G.neighborhood)
    (hx : ContinuousAt x q)
    (hq : (G.gauge q).sourceEquiv δ hδ 4 (x q) ∈ (T q).region)
    (hRegions : ∀ᶠ p in 𝓝 q, (G.gauge p).sourceEquiv δ hδ 4 (x p) ∈ (T p).region) :
    ContinuousAt (fun p ↦ (T p).compactValues ((G.gauge p).sourceEquiv δ hδ 4 (x p))) q := by
  have hRead : ContinuousAt (fun p ↦ valueReader G T₀ p (x p)) q :=
    (continuous_valueReader G T₀).continuousAt.clm_apply hx
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [hRegions, (Metric.continuousAt_iff'.mp hRead) ε hε] with p hp hDist
  exact (dist_cylindrical_compactValues_le_gaugeValue G hδ T₀ p q (T p) (T q)
    (x p) (x q) hp hq).trans_lt hDist

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eqOn_cylindrical_compactValues_pullback_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eqOn_cylindrical_compactValues_pullback_gauge

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.dist_cylindrical_compactValues_le_gaugeValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.dist_cylindrical_compactValues_le_gaugeValue

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.continuousAt_cylindrical_compactValues_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.continuousAt_cylindrical_compactValues_of_gauge
