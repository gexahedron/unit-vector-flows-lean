module

public import JainFirst.Unconditional.CompactCompositionError.Tails
import all JainFirst.Native.BlockF2ClosedCore
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The shared chord controls the entire growing patch for arbitrary exact end thresholds. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Analysis JainFirst.Unconditional.ContinuationEndJets
variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

  [FiniteDimensional ℝ E] [I.Boundaryless]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option linter.unusedSectionVars false

theorem end_middle_coordinates {F G : ContinuationData form}
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {δ : ℝ} (hRate : EndpointRateSupplier P L₀ L₁ δ)
    {l r' : ℝ} (hF : F.ExactOnStripData P (Ici l)) (hG : G.ExactOnStripData P (Iic r'))
    {x : HamiltonianChord P L₀ L₁} {a b : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (u : ContinuationStrip F (fun _ ↦ L₀) (fun _ ↦ L₁) x.val a)
    (v : ContinuationStrip G (fun _ ↦ L₀) (fun _ ↦ L₁) b x.val) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ closedStrip, |z.1| < 7*T/16 →
      C.straight u.map (z + (T,0)) ∈ C.chart.source ∧
      C.straight v.map (z - (T,0)) ∈ C.chart.source ∧
      ‖cutoffCoordinate C u.map v.map T z‖ ≤ ε ∧
      (z ∈ openStrip → ‖fderiv ℝ (cutoffCoordinate C u.map v.map T) z‖ ≤ ε) := by
  intro ε hε
  obtain ⟨r, hr, hδr, h⟩ := hRate false (s₀ := l) hF
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u x rfl
  obtain ⟨q, hq, hδq, k⟩ := hRate true (s₀ := r') hG
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) v x rfl
  let rate := min r q
  have hrate : 0 < rate := lt_min hr hq
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u hrate
    (endJetsAt_mono_rate h (min_le_left _ _))
  obtain ⟨Bv, hBv, hv⟩ := coordinate_endJets C i x.property.2.2.1 v hrate
    (endJetsAt_mono_rate k (min_le_right _ _))
  obtain ⟨c,hc⟩ := exists_abs_deriv_pregluingCutoff_le
  let L := max c 0
  have hL : 0 ≤ L := le_max_right _ _
  let η := ε/(2*(L+1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 2*(L+1)*η = ε := mul_div_cancel₀ _ (by positivity)
  have he (B : ℝ) : ∀ᶠ T in atTop, B * Real.exp (-rate * (T/2)) ≤ η := by
    have hh : Tendsto (fun T : ℝ ↦ T/2) atTop atTop := tendsto_id.atTop_div_const two_pos
    have ht : Tendsto (fun T : ℝ ↦ B * Real.exp (-rate * (T/2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hh.const_mul_atTop hrate)).const_mul B
    exact ht.eventually (ge_mem_nhds hη)
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hu
  obtain ⟨s₁,hs₁⟩ := eventually_atBot.1 hv
  filter_upwards [he Bu,he Bv,eventually_ge_atTop (2*s₀),eventually_ge_atTop (-2*s₁),
    eventually_ge_atTop (0 : ℝ)] with T hb₀ hb₁ ht₀ ht₁ ht
  intro z hz hwidth
  have hw := abs_lt.mp hwidth
  let l := z+(T,0)
  let right := z-(T,0)
  have hl : T/2 ≤ l.1 := by change _ ≤ z.1 + T; linarith
  have hr' : right.1 ≤ -(T/2) := by change z.1 - T ≤ _; linarith
  have hl₂ : l.2 = z.2 := add_zero _
  have hr₂ : right.2 = z.2 := sub_zero _
  let f := C.chart ∘ C.straight u.map
  let g := C.chart ∘ C.straight v.map
  obtain ⟨hlc,hlb⟩ := hs₀ l.1 (by linarith) l.2 (hl₂.symm ▸ (show z.2 ∈ Width from hz))
  obtain ⟨hrc,hrb⟩ := hs₁ right.1 (by linarith) right.2 (hr₂.symm ▸ (show z.2 ∈ Width from hz))
  have hu' : ‖f l‖ + ‖fderivWithin ℝ f closedStrip l‖ ≤ η := by
    refine hlb.trans (le_trans ?_ hb₀)
    apply mul_le_mul_of_nonneg_left _ hBu.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (hl.trans (le_abs_self _)) (neg_nonpos.mpr hrate.le))
  have hv' : ‖g right‖ + ‖fderivWithin ℝ g closedStrip right‖ ≤ η := by
    refine hrb.trans (le_trans ?_ hb₁)
    apply mul_le_mul_of_nonneg_left _ hBv.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (le_trans (by linarith : T/2 ≤ -right.1) (neg_le_abs _)) (neg_nonpos.mpr hrate.le))
  have hfu : ‖f l‖ ≤ η := (le_add_of_nonneg_right (norm_nonneg _)).trans hu'
  have hgv : ‖g right‖ ≤ η := (le_add_of_nonneg_right (norm_nonneg _)).trans hv'
  refine ⟨hlc,hrc,?_,?_⟩
  · have hval := norm_preglue_sub_le (x := fun _ ↦ (0 : V))
      (u := f) (v := g) (R := T) (z := z)
    simp only [sub_zero] at hval
    exact hval.trans ((add_le_add hfu hgv).trans (by nlinarith))
  · intro ho
    have hlo : l ∈ openStrip := by change l.2 ∈ Ioo (0 : ℝ) 1; rw [hl₂]; exact ho
    have hro : right ∈ openStrip := by change right.2 ∈ Ioo (0 : ℝ) 1; rw [hr₂]; exact ho
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hlo)] at hu'
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hro)] at hv'
    have hfd : DifferentiableAt ℝ f l := by
      apply MDifferentiableAt.differentiableAt
      apply (C.chart.mdifferentiableAt (by simp) hlc).comp l
      exact ((C.straight_smooth u.map u.smooth).contMDiffAt
        (mem_of_superset (stripClosed_mem_nhds hlo) fun _ hx ↦ ⟨mem_univ _,hx⟩)).mdifferentiableAt (by simp)
    have hgd : DifferentiableAt ℝ g right := by
      apply MDifferentiableAt.differentiableAt
      apply (C.chart.mdifferentiableAt (by simp) hrc).comp right
      exact ((C.straight_smooth v.map v.smooth).contMDiffAt
        (mem_of_superset (stripClosed_mem_nhds hro) fun _ hx ↦ ⟨mem_univ _,hx⟩)).mdifferentiableAt (by simp)
    have hd := norm_fderiv_preglue_sub_le (R := T) (z := z) (u := f) (v := g)
      (hasDerivAt_const z.2 (0 : V)) hfd hgd
    simp only [sub_zero, ContinuousLinearMap.smulRight_zero] at hd
    refine hd.trans ?_
    have hf' := mul_le_mul ((hc z.1).trans (le_max_left c 0)) hfu (norm_nonneg _) hL
    have hg' := mul_le_mul ((hc (-z.1)).trans (le_max_left c 0)) hgv (norm_nonneg _) hL
    change |deriv pregluingCutoff z.1| * ‖f l‖ + ‖fderiv ℝ f l‖ +
      (|deriv pregluingCutoff (-z.1)| * ‖g right‖ + ‖fderiv ℝ g right‖) ≤ ε
    linarith [norm_nonneg (f l),norm_nonneg (g right)]

end JainFirst.Unconditional.CompactCompositionInverse
