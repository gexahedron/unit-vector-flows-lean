module

public import JainFirst.Pairwise.TrineSpatialGluingNeckControl
public import JainFirst.Floer.StripBreakClock
public import JainFirst.Floer.StripClassConcatenation
public import JainFirst.Floer.SignedSquareReparametrization
public import JainFirst.Floer.StripEndTopology
public import JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# Actual pregluing clocks near the broken pair

The original compactified strip tails, the literal translated exterior
formulas and the central chord-chart estimate control the entire neck.
They construct an end-fixing longitudinal clock for which the literal
preglue is uniformly close to the actual sewn square. Neither the trial
map being a solution nor a class-conservation premise is required.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_start
  lengthShift_finish lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}

/-- A single positive cut controls both entire original compactified
tails, including their common limiting chord. -/
theorem exists_trineGluing_compact_tail_cut
    (u : Strip D middle output) (v : Strip D input middle) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > (0 : ℝ),
      (∀ s ≥ stripParameter T, ∀ t : CI, dist (u.map (s,t)) (middle.val t) < ε) ∧
      (∀ s ≤ stripParameter (-T), ∀ t : CI, dist (v.map (s,t)) (middle.val t) < ε) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput ε hε)
  obtain ⟨b,hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atOutput ε hε)
  let T := max 1 (max a (-b))
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hTa : a ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTb : -T ≤ b := by
    have h : -b ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  refine ⟨T,hT,?_,?_⟩
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo T).1.not_ge hs).elim
    · change dist (u.map (chordFinish,t)) (middle.val t) < ε
      rw [u.atInput,dist_self]
      exact hε
    · have hx : T ≤ x := stripParameter_strictMono.le_iff_le.mp hs
      exact (ContinuousMap.dist_apply_le_dist (f := u.slice x) (g := middle.val) t).trans_lt
        (ha x (hTa.trans hx))
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · change dist (v.map (chordStart,t)) (middle.val t) < ε
      rw [v.atOutput,dist_self]
      exact hε
    · exact ((V4.stripParameter_val_mem_Ioo (-T)).2.not_ge hs).elim
    · have hx : x ≤ -T := stripParameter_strictMono.le_iff_le.mp hs
      exact (ContinuousMap.dist_apply_le_dist (f := v.slice x) (g := middle.val) t).trans_lt
        (hb x (hx.trans hTb))

/-- The literal compactified preglue admits a longitudinal clock which
fixes both ends and is uniformly close to the genuine concatenation of
the original two strips. All metric controls are derived from pregluing.
The result applies to every continuous compactification with the literal
readback and the original full exterior chord paths. -/
theorem eventually_trinePreglue_close_concatenation
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ m : C(Square,P),
      EqOn (stripMap m)
        (chordFlowChartPreglue D isSymplectic_trineProductForm u v ψ ℓ) Floer.closedStrip →
      (∀ t : CI, m (chordStart,t) = output.val t) →
      (∀ t : CI, m (chordFinish,t) = input.val t) →
      ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
        dist (m.comp (squareLengthReparam q)) (u.concatenationMap v) < ε := by
  obtain ⟨T,hT,hTailL,hTailR⟩ := exists_trineGluing_compact_tail_cut u v (half_pos hε)
  filter_upwards [eventually_ge_atTop (T+1),
    eventually_trineChordFlowPreglue_neck_close D u v ψ hm hzero (half_pos hε)]
    with ℓ hℓ hCenter m hmap hOut hIn
  let a := stripParameter T
  let b := stripParameter (-T)
  let c := stripParameter 0
  let l : C(CI,CI) :=
    ⟨lengthShift (-ℓ), continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  let r : C(CI,CI) :=
    ⟨lengthShift ℓ, continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  have hl₀ : l 0 = 0 := lengthShift_start _
  have hr₁ : r 1 = 1 := lengthShift_finish _
  have ha : a < 1 := (V4.stripParameter_val_mem_Ioo T).2
  have hb : 0 < b := (V4.stripParameter_val_mem_Ioo (-T)).1
  have hla : l a = stripParameter (T-ℓ) := by
    change lengthShift (-ℓ) (stripParameter T) = _
    simp only [lengthShift_stripParameter,sub_eq_add_neg]
  have hrb : r b = stripParameter (-T+ℓ) := lengthShift_stripParameter _ _
  have hlc : l a ≤ c := by
    rw [hla]
    exact stripParameter_strictMono.monotone (by linarith)
  have hcr : c ≤ r b := by
    rw [hrb]
    exact stripParameter_strictMono.monotone (by linarith)
  have hRead (s : ℝ) (t : CI) : m (stripParameter s,t) =
      chordFlowChartPreglue D isSymplectic_trineProductForm u v ψ ℓ (s,t.val) := by
    simpa only [stripMap,projIcc_of_mem zero_le_one t.property] using
      hmap (show (s,t.val) ∈ Floer.closedStrip from t.property)
  have hLeft (s : ℝ) (hs : s ≤ -1) (t : CI) :
      m (stripParameter s,t) = u.map (stripParameter (s+ℓ),t) := by
    rw [hRead, chordFlowChartPreglue_left D isSymplectic_trineProductForm u v ψ ℓ
      (z := (s,t.val)) t.property hs]
    simp only [stripMap,Prod.mk_add_mk,add_zero,projIcc_of_mem zero_le_one t.property]
  have hRight (s : ℝ) (hs : 1 ≤ s) (t : CI) :
      m (stripParameter s,t) = v.map (stripParameter (s-ℓ),t) := by
    rw [hRead, chordFlowChartPreglue_right D isSymplectic_trineProductForm u v ψ ℓ
      (z := (s,t.val)) t.property hs]
    simp only [stripMap,Prod.mk_sub_mk,sub_zero,projIcc_of_mem zero_le_one t.property]
  have hLeftComparison : ∀ s ≤ a, ∀ t,
      dist (m (l s,t)) (u.compactifiedPath s t) < ε := by
    intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · change dist (m (lengthShift (-ℓ) chordStart,t)) (u.map (chordStart,t)) < ε
      rw [lengthShift_start,hOut,u.atOutput,dist_self]
      exact hε
    · exact (ha.not_ge hs).elim
    · have hx : x ≤ T := stripParameter_strictMono.le_iff_le.mp hs
      change dist (m (lengthShift (-ℓ) (stripParameter x),t)) (u.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hs' : x + -ℓ ≤ -1 := by linarith
      rw [hLeft _ hs',neg_add_cancel_right,dist_self]
      exact hε
  have hRightComparison : ∀ s ≥ b, ∀ t,
      dist (m (r s,t)) (v.compactifiedPath s t) < ε := by
    intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact (hb.not_ge hs).elim
    · change dist (m (lengthShift ℓ chordFinish,t)) (v.map (chordFinish,t)) < ε
      rw [lengthShift_finish,hIn,v.atInput,dist_self]
      exact hε
    · have hx : -T ≤ x := stripParameter_strictMono.le_iff_le.mp hs
      change dist (m (lengthShift ℓ (stripParameter x),t)) (v.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hs' : 1 ≤ x+ℓ := by linarith
      rw [hRight _ hs',add_sub_cancel_right,dist_self]
      exact hε
  have hNeck : ∀ s ∈ Icc (l a) (r b), ∀ t : CI,
      dist (m (s,t)) (middle.val t) < ε/2 := by
    intro s hs t
    rw [hla,hrb] at hs
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (T-ℓ)).1.not_ge hs.1).elim
    · exact ((V4.stripParameter_val_mem_Ioo (-T+ℓ)).2.not_ge hs.2).elim
    · have hx₀ : T-ℓ ≤ x := stripParameter_strictMono.le_iff_le.mp hs.1
      have hx₁ : x ≤ -T+ℓ := stripParameter_strictMono.le_iff_le.mp hs.2
      by_cases hL : x ≤ -1
      · rw [hLeft x hL]
        exact hTailL _ (stripParameter_strictMono.monotone (by linarith)) t
      by_cases hR : 1 ≤ x
      · rw [hRight x hR]
        exact hTailR _ (stripParameter_strictMono.monotone (by linarith)) t
      rw [hRead]
      exact hCenter x ⟨(lt_of_not_ge hL).le,(lt_of_not_ge hR).le⟩ t
  obtain ⟨q,hq₀,hq₁,hClose⟩ := exists_squareLengthReparam_close_of_two_level_controls
    m u.compactifiedPath v.compactifiedPath l r hl₀ hr₁ ha hb hlc hcr hε
    hLeftComparison hRightComparison hNeck hTailL hTailR
  exact ⟨q,hq₀,hq₁,hClose⟩

end JainFirst.Pairwise.TrineAmbient
