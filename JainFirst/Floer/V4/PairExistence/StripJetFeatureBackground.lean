module

public import JainFirst.Analysis.BoundedOpenComposition
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Bounded background from compactified position and its first strip jets

The same compact feature values are used on the whole cylindrical chart.
Clamping is only the extension beyond its transverse boundary. Bounded
first jets yield the exact compact-range condition for any open coefficient
domain depending on the position features.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Native.StripAnalysis

open Floer JainFirst.Analysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Separate finite bounds for the two tails and continuity on the compact
core give one uniform bound for the actual full first jet. -/
theorem exists_closedStrip_fderivWithin_bound_of_tails {f : Point → V}
    (hf : ContDiffOn ℝ 1 f S)
    (hLeft : ∃ L : ℝ, ∀ᶠ s in atBot, ∀ t ∈ Width, ‖fderivWithin ℝ f S (s, t)‖ ≤ L)
    (hRight : ∃ R : ℝ, ∀ᶠ s in atTop, ∀ t ∈ Width, ‖fderivWithin ℝ f S (s, t)‖ ≤ R) :
    ∃ B ≥ 0, ∀ z ∈ S, ‖fderivWithin ℝ f S z‖ ≤ B := by
  obtain ⟨L, hL⟩ := hLeft
  obtain ⟨R, hR⟩ := hRight
  obtain ⟨a, ha⟩ := eventually_atBot.1 hL
  obtain ⟨b, hb⟩ := eventually_atTop.1 hR
  let K : Set Point := Icc a b ×ˢ Width
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).mono fun _ hz ↦ hz.2)
  let B := max (max L R) (max D 0)
  refine ⟨B, (le_max_right D 0).trans (le_max_right _ _), ?_⟩
  rintro ⟨s, t⟩ ht
  by_cases hs : s ≤ a
  · exact (ha s hs t ht).trans ((le_max_left L R).trans (le_max_left _ _))
  by_cases hbs : b ≤ s
  · exact (hb s hbs t ht).trans ((le_max_right L R).trans (le_max_left _ _))
  exact (hD (s, t) ⟨⟨le_of_not_ge hs, le_of_not_ge hbs⟩, ht⟩).trans
    ((le_max_left D 0).trans (le_max_right _ _))

/-- The bounded background has the actual first closed-strip derivatives.
The first projection of the closure of its range lies in the original
compactified position image. -/
theorem exists_stripJetFeatureBackground (f : C(Square, V))
    (hf : ContDiffOn ℝ 1 (stripMap f) S) {D : ℝ}
    (hD : ∀ z ∈ S, ‖fderivWithin ℝ (stripMap f) S z‖ ≤ D) :
    ∃ b : Point →ᵇ (V × (V × V)),
      (∀ z ∈ S, b z = (stripMap f z, fderivWithin ℝ (stripMap f) S z (1, 0),
        fderivWithin ℝ (stripMap f) S z (0, 1))) ∧
      closure (range b) ⊆ Prod.fst ⁻¹' range f := by
  let clamp (z : Point) : Point := (z.1, (chordParameter z.2 : ℝ))
  have hClamp : Continuous clamp :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hmem (z : Point) : clamp z ∈ S := (chordParameter z.2).property
  have hClampEq (z : Point) (hz : z ∈ S) : clamp z = z := by
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    exact Prod.ext rfl ht
  let Q := fderivWithin ℝ (stripMap f) S
  let g (z : Point) : V × (V × V) :=
    (stripMap f (clamp z), Q (clamp z) (1, 0), Q (clamp z) (0, 1))
  have hc : Continuous (Q ∘ clamp) :=
    (hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).comp_continuous hClamp hmem
  have hs : Continuous (stripMap f ∘ clamp) := hf.continuousOn.comp_continuous hClamp hmem
  have hg : Continuous g := hs.prodMk
    ((hc.clm_apply (continuous_const (y := (1, 0)))).prodMk
      (hc.clm_apply (continuous_const (y := (0, 1)))))
  have hImage : IsCompact (range f) := isCompact_range f.continuous
  obtain ⟨B, hB⟩ := hImage.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hgB (z : Point) : ‖g z‖ ≤ max B D := by
    have hF : ‖stripMap f (clamp z)‖ ≤ B :=
      hB _ (mem_range_self (stripParameter (clamp z).1, chordParameter (clamp z).2))
    have hQ : ‖Q (clamp z)‖ ≤ D := hD _ (hmem z)
    have hsB : ‖Q (clamp z) (1, 0)‖ ≤ D := (by simpa using (Q (clamp z)).le_opNorm (1, 0) :
      ‖Q (clamp z) (1, 0)‖ ≤ ‖Q (clamp z)‖).trans hQ
    have htB : ‖Q (clamp z) (0, 1)‖ ≤ D := (by simpa using (Q (clamp z)).le_opNorm (0, 1) :
      ‖Q (clamp z) (0, 1)‖ ≤ ‖Q (clamp z)‖).trans hQ
    change max ‖stripMap f (clamp z)‖ (max ‖Q (clamp z) (1, 0)‖ ‖Q (clamp z) (0, 1)‖) ≤ _
    exact max_le (hF.trans (le_max_left _ _)) ((max_le hsB htB).trans (le_max_right _ _))
  let b := BoundedContinuousFunction.ofNormedAddCommGroup g hg _ hgB
  refine ⟨b, ?_, closure_minimal ?_ (hImage.isClosed.preimage continuous_fst)⟩
  · intro z hz
    change g z = _
    unfold g
    rw [hClampEq z hz]
  · rintro _ ⟨z, rfl⟩
    exact mem_range_self (stripParameter (clamp z).1, chordParameter (clamp z).2)

/-- The constructed feature background belongs to the actual open
composition domain as soon as the compactified feature positions do. -/
theorem exists_stripJetFeatureBackground_mem_domain (f : C(Square, V))
    (hf : ContDiffOn ℝ 1 (stripMap f) S) {U : Set V} (hU : range f ⊆ U)
    (hLeft : ∃ L : ℝ, ∀ᶠ s in atBot, ∀ t ∈ Width,
      ‖fderivWithin ℝ (stripMap f) S (s, t)‖ ≤ L)
    (hRight : ∃ R : ℝ, ∀ᶠ s in atTop, ∀ t ∈ Width,
      ‖fderivWithin ℝ (stripMap f) S (s, t)‖ ≤ R) :
    ∃ b ∈ boundedCompositionDomain (U ×ˢ (univ : Set (V × V))),
      closure (range b) ⊆ Prod.fst ⁻¹' range f ∧
        ∀ z ∈ S, (b : Point → V × (V × V)) z =
          (stripMap f z, fderivWithin ℝ (stripMap f) S z (1, 0),
            fderivWithin ℝ (stripMap f) S z (0, 1)) := by
  obtain ⟨D, _, hD⟩ := exists_closedStrip_fderivWithin_bound_of_tails hf hLeft hRight
  obtain ⟨b, hb, hproj⟩ := exists_stripJetFeatureBackground f hf hD
  exact ⟨b, fun v hv ↦ ⟨hU (hproj hv), mem_univ _⟩, hproj, hb⟩

end JainFirst.Native.StripAnalysis

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis

local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

/-- The actual compact feature image and both derivative bounds give the
bounded graph-strip background in its open finite-feature domain. -/
theorem exists_roundGraphSpatialJetBackground
    {U : Set (RoundGraphSpatialFeature E)} (hU : range (roundGraphSpatialFeatures G φ u T) ⊆ U)
    (hLeft : ∃ L : ℝ, ∀ᶠ s in atBot, ∀ t ∈ Width,
      ContinuousLinearMap.opNorm (fderivWithin ℝ (roundGraphSpatialFeatureMap G φ u T) S (s, t)) ≤ L)
    (hRight : ∃ R : ℝ, ∀ᶠ s in atTop, ∀ t ∈ Width,
      ContinuousLinearMap.opNorm (fderivWithin ℝ (roundGraphSpatialFeatureMap G φ u T) S (s, t)) ≤ R) :
    ∃ (b : Point →ᵇ RoundGraphSpatialJetFeatures E),
      b ∈ boundedCompositionDomain (U ×ˢ (univ : Set ((RoundGraphSpatialFeature E) × (RoundGraphSpatialFeature E)))) ∧
      closure (range b) ⊆ Prod.fst ⁻¹' range (roundGraphSpatialFeatures G φ u T) ∧
        ∀ z ∈ S, b z = roundGraphSpatialJetAt G φ u T z :=
  exists_stripJetFeatureBackground_mem_domain (roundGraphSpatialFeatures G φ u T)
    ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).of_le (by simp)) hU hLeft hRight

end JainFirst.Floer.V4
