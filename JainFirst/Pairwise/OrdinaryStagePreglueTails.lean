module

public import JainFirst.Pairwise.OrdinaryStagePreglue
public import JainFirst.Unconditional.SelectedWeight.ConsumerFit
public import JainFirst.StripGluingChartBounds
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# Actual ordinary-stage neck charts and a rate above the retained weight

The selected family's own round chord neighbourhood gives a closed ball in
its already selected simultaneous boundary chart. On that ball the actual
reverse-flow equation has the round product structure. The two native tails
have one exponential C1 rate strictly greater than the original weight.
The rate and chart precede the strips; only constants and tail thresholds
depend on the strips. No generic or regular member of the family is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "M" => (D → UnitSphere)
local notation "W" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "J₀" => potentialProductStructure D
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

variable {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL)

/-- One closed coordinate ball in the retained middle-chord chart lies in
the actual round neck tube for every transverse time, including both sides. -/
theorem exists_round_ball {s : Finset E} (hs : HeightStage G s)
    (middle : mixedStageChord G (P.data s) s) (c : ChartAt G φ P s middle) :
    ∃ r > (0 : ℝ), closedBall (0 : W) r ⊆ c.chart.target ∧
      ∀ t ∈ Width, ∀ y ∈ closedBall (0 : W) r, ∀ w : W,
        chordFlowPulledStructure (P.data s) (hσ).isNondegenerate (c.chart.symm y) t w =
          (J₀).toEndomorphism (c.chart.symm y) w := by
  obtain ⟨U, hU, hChord, hJ⟩ := P.ends_round s hs s middle
  let K : Set (ℝ × W) := (univ : Set ℝ) ×ˢ c.chart.target
  let f (q : ℝ × W) := (q.1, chordFlowChartTube (I := Iₛ) (P.data s) c.chart q)
  have hF : ContinuousOn f K :=
    continuousOn_fst.prodMk
      (chordFlowChartTube_smooth (P.data s) (hσ).isNondegenerate c.chart).continuousOn
  have hO : IsOpen (K ∩ f ⁻¹' U) :=
    hF.isOpen_inter_preimage (isOpen_univ.prod c.chart.open_target) hU
  have hzeroT : (0 : W) ∈ c.chart.target := c.center_zero ▸ c.chart.map_source c.center_mem
  have hInv : c.chart.symm 0 = middle.val chordStart := by
    rw [← c.center_zero]
    exact c.chart.toPartialEquiv.left_inv c.center_mem
  have hContained : Width ×ˢ ({0} : Set W) ⊆ K ∩ f ⁻¹' U := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    change t ∈ Width at ht
    have hy' : y = 0 := mem_singleton_iff.mp hy
    subst y
    refine ⟨⟨mem_univ _, hzeroT⟩, ?_⟩
    have hc : chordFlow (I := Iₛ) (P.data s) 0 t (middle.val chordStart) =
        middle.val (chordParameter t) := by
      have hpar : (chordParameter t).val = t := congrArg Subtype.val
        (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
      simpa only [hpar] using
        chord_eq_flow (P.data s) (hσ).isNondegenerate middle (chordParameter t)
    change f (t, 0) ∈ U
    simpa only [f, chordFlowChartTube, hInv, hc] using hChord t ht
  obtain ⟨O₁, O₂, _, hO₂, hW, hZ, hSub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hContained
  obtain ⟨ρ, hρ, hBall⟩ :=
    Metric.mem_nhds_iff.mp (hO₂.mem_nhds (hZ (mem_singleton (0 : W))))
  have hClose : closedBall (0 : W) (ρ / 2) ⊆ O₂ :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hBall
  have hSmall : Width ×ˢ closedBall (0 : W) (ρ / 2) ⊆ K ∩ f ⁻¹' U :=
    fun q hq ↦ hSub ⟨hW hq.1, hClose hq.2⟩
  have hTarget : closedBall (0 : W) (ρ / 2) ⊆ c.chart.target := by
    intro y hy
    have ht : (0 : ℝ) ∈ Width := ⟨le_rfl, zero_le_one⟩
    exact (hSmall (show ((0 : ℝ), y) ∈ Width ×ˢ closedBall (0 : W) (ρ / 2)
      from ⟨ht, hy⟩)).1.2
  refine ⟨ρ / 2, half_pos hρ, hTarget, ?_⟩
  intro t ht y hy w
  have hY : f (t, y) ∈ U :=
    (hSmall (show (t, y) ∈ Width ×ˢ closedBall (0 : W) (ρ / 2) from ⟨ht, hy⟩)).2
  have hY' : (t, chordFlow (I := Iₛ) (P.data s) 0 t (c.chart.symm y)) ∈ U := by
    simpa only [f, chordFlowChartTube] using hY
  exact chordFlowPulledStructure_eq_round_at_height (P.data s) a
    (mixedStageCompatibleCore_chordVectorField a (P.height s hs))
    t (c.chart.symm y) (hJ _ hY') w

/-- Decreasing the positive decay rate preserves a bound with a harmless
strictly positive enlargement of its constant. -/
private theorem bound_at_smaller_rate {C r κ x b : ℝ} (hC : 0 ≤ C) (hκr : κ ≤ r)
    (hb : b ≤ C * Real.exp (-r * |x|)) :
    b ≤ (C + 1) * Real.exp (-κ * |x|) := by
  have he : Real.exp (-r * |x|) ≤ Real.exp (-κ * |x|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])
  exact hb.trans (mul_le_mul (by linarith) he (Real.exp_nonneg _) (by linarith))

/-- A single rate above the retained weight, chosen before the strips, gives
the actual within-strip C1 estimates of both members of every matching pair
in the one retained chart. No full-plane extension hypothesis is used. -/
theorem exists_matchingTailC1 {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : HeightStage G s)
    (input middle output : mixedStageChord G (P.data s) s)
    (c : ChartAt G φ P s middle) :
    ∃ κ > (0 : ℝ), δ < κ ∧
      ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ K > (0 : ℝ),
        (∀ᶠ x in atTop, ∀ t ∈ Width,
          stripMap (chordFlowStraightenedMap (hσ).isNondegenerate u) (x, t) ∈ c.chart.source ∧
          ‖c.chart (stripMap (chordFlowStraightenedMap (hσ).isNondegenerate u) (x, t))‖ +
            ‖fderivWithin ℝ (c.chart ∘ stripMap
              (chordFlowStraightenedMap (hσ).isNondegenerate u)) Floer.closedStrip (x, t)‖ ≤
                K * Real.exp (-(κ * x))) ∧
        (∀ᶠ x in atBot, ∀ t ∈ Width,
          stripMap (chordFlowStraightenedMap (hσ).isNondegenerate v) (x, t) ∈ c.chart.source ∧
          ‖c.chart (stripMap (chordFlowStraightenedMap (hσ).isNondegenerate v) (x, t))‖ +
            ‖fderivWithin ℝ (c.chart ∘ stripMap
              (chordFlowStraightenedMap (hσ).isNondegenerate v)) Floer.closedStrip (x, t)‖ ≤
                K * Real.exp (κ * x)) := by
  obtain ⟨ru, hru, hδu, ⟨χ, hχ, hχ₀, hDu⟩, -⟩ :=
    stageWeight_endDecay G φ P hw hs middle output
  obtain ⟨rv, hrv, hδv, -, ⟨η, hη, hη₀, hDv⟩⟩ :=
    stageWeight_endDecay G φ P hw hs input middle
  let κ := min ru rv
  have hκ : 0 < κ := lt_min hru hrv
  have hδκ : δ < κ := lt_min hδu hδv
  refine ⟨κ, hκ, hδκ, fun u v ↦ ?_⟩
  obtain ⟨Cu, hCu, hu⟩ := hDu u
  obtain ⟨Cv, hCv, hv⟩ := hDv v
  have hu' := hu.mono fun x hx t ht ↦
    bound_at_smaller_rate hCu (min_le_left ru rv) (hx t ht)
  have hv' := hv.mono fun x hx t ht ↦
    bound_at_smaller_rate hCv (min_le_right ru rv) (hx t ht)
  have hb : Band ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  have hUS := ((chordFlowStraightenedMap_smooth (hσ).isNondegenerate u).of_le
    (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono hb
  have hVS := ((chordFlowStraightenedMap_smooth (hσ).isNondegenerate v).of_le
    (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono hb
  have hUl := chordFlowStraightened_tendsto_end hσ u false
  have hVl := chordFlowStraightened_tendsto_end hσ v true
  obtain ⟨Bu, hBu, hBu'⟩ := StripGluing.exists_exp_end_bound_changeChart
    χ c.chart hχ c.center_mem hχ₀ c.center_zero hUS hUl
    (by linarith : 0 < Cu + 1) (fun x ↦ -κ * |x|) hu'
  obtain ⟨Bv, hBv, hBv'⟩ := StripGluing.exists_exp_end_bound_changeChart
    η c.chart hη c.center_mem hη₀ c.center_zero hVS hVl
    (by linarith : 0 < Cv + 1) (fun x ↦ -κ * |x|) hv'
  have hEq : Band = Floer.closedStrip := le_antisymm hb (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  refine ⟨max Bu Bv, hBu.trans_le (le_max_left _ _), ?_, ?_⟩
  · filter_upwards [hBu', eventually_ge_atTop (0 : ℝ)] with x hx hnon t ht
    refine ⟨(hx t ht).1, ?_⟩
    have h := (hx t ht).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left Bu Bv) (Real.exp_nonneg _))
    simpa only [hEq, abs_of_nonneg hnon, neg_mul] using h
  · filter_upwards [hBv', eventually_le_atBot (0 : ℝ)] with x hx hnon t ht
    refine ⟨(hx t ht).1, ?_⟩
    have h := (hx t ht).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right Bu Bv) (Real.exp_nonneg _))
    simpa only [hEq, abs_of_nonpos hnon, neg_mul_neg] using h

end JainFirst.Pairwise.OrdinaryStagePreglue
