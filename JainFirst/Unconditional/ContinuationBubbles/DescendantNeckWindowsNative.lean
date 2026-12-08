module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckWindows
public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsPhysicalBound
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! A localized annular seed means positive original mass in shrinking
balls which are small compared to the distance from the inner anchor.
This is enough to produce a normalized child in that genuine annular
regime. Plain positive mass on a long annulus is not the hypothesis. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

private theorem native_affineFootprint_ball (x : ℂ) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    ContinuationBubbles.affineFootprint x d (ball 0 s) = ball x (d*s) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_lt_mul_of_pos_left hz hd
  · intro hq
    refine ⟨(q-x)/(d : ℂ),?_,?_⟩
    · rw [mem_ball,dist_zero_right,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hd,div_lt_iff₀ hd]
      simpa only [mem_ball,dist_eq_norm,mul_comm d s] using hq
    · change x + (d : ℂ) * ((q-x)/(d : ℂ)) = q
      field_simp
      ring

variable {X H M V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "S" => StripCompactness.complexStrip

omit [FiniteDimensional ℝ X] [I.Boundaryless] [FiniteDimensional ℝ V] in
/-- The genuine small-ball charge becomes actual parent-relative
concentration, with exactly the one original Jacobian. -/
theorem native_neck_seed_gives_relative_concentration
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (x : ℕ → ℂ) {d ρ : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hRel : Tendsto (fun n ↦ ρ n / d n) atTop (𝓝 0)) {η : ℝ}
    (hMass : ∀ n, η ≤ ∫ z in ball (x n) (ρ n), continuationBubbleComplexDensity (u (σ n)) z) :
    ∀ s > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball 0 s,
      affineDensityPullback (x n) (d n) (continuationBubbleComplexDensity (u (σ n))) z := by
  intro s hs
  filter_upwards [hRel.eventually (gt_mem_nhds hs)] with n hn
  let f := continuationBubbleComplexDensity (u (σ n))
  have hBall : ball (x n) (ρ n) ⊆ ball (x n) (d n*s) :=
    ball_subset_ball (by simpa only [mul_comm] using ((div_lt_iff₀ (hd n)).1 hn).le)
  have hM : (∫ z in ball (x n) (ρ n), f z) ≤ ∫ z in ball (x n) (d n*s), f z :=
    setIntegral_mono_set (continuationBubbleComplexDensity_integrable (u (σ n))).integrableOn
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet
        (fun z _ ↦ continuationBubbleComplexDensity_nonneg (u (σ n)) z)) hBall.eventuallySubset
  have hEq : (∫ z in ball (x n) (d n*s), f z) =
      ∫ z in ball (0 : ℂ) s, affineDensityPullback (x n) (d n) f z := by
    rw [← native_affineFootprint_ball (x n) (hd n)]
    simpa only [ContinuationBubbles.affineFootprint,StripCompactness.affineFootprint,
      affineDensityPullback,planeRescale,Complex.real_smul] using
      StripCompactness.integral_affineFootprint (K := ball (0 : ℂ) s) isOpen_ball.measurableSet
        (x n) (hd n).ne' f
  exact (hMass n).trans (hM.trans_eq hEq)

/-- A localized genuine annular concentration produces a new normalized
native chart on the same sequence, separated from the existing inner
chart at the larger width. This is a normalization/exclusion theorem,
not existence of a limiting child or exhaustion of diffuse neck energy. -/
theorem exists_normalized_native_neck_child
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hf : form.IsNondegenerate) {e : M → V} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hK' : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData form}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (x inner : ℕ → ℂ) {r ρ : ℕ → ℝ}
    (hd : ∀ n, 0 < dist (x n) (inner n))
    (hd₀ : Tendsto (fun n ↦ dist (x n) (inner n)) atTop (𝓝 0))
    (hInner : Tendsto (fun n ↦ |r n| / dist (x n) (inner n)) atTop (𝓝 0))
    (hRel : Tendsto (fun n ↦ ρ n / dist (x n) (inner n)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hMass : ∀ n, η ≤ ∫ z in ball (x n) (ρ n), continuationBubbleComplexDensity (u (σ n)) z) :
    ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, c n ∈ S) ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c n) (x (τ n)) / dist (x (τ n)) (inner (τ n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε n / dist (x (τ n)) (inner (τ n))) atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n*R n / dist (x (τ n)) (inner (τ n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c n) (inner (τ n)) / max |r (τ n)| (ε n)) atTop atTop ∧
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (originalEmbeddedBubbleGraph e (u (σ (τ n)))) S (c n)‖ = 1 ∧
        ∀ y ∈ S, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (originalEmbeddedBubbleGraph e (u (σ (τ n)))) S y‖ ≤ 2 := by
  let d (n : ℕ) := dist (x n) (inner n)
  let g (n : ℕ) := originalEmbeddedBubbleGraph e (u n)
  obtain ⟨C,hC,B,hB,hBer⟩ := exists_original_physical_graph_density_bound_on_exact_tails
    hf u he he' hK hK' hCut hNeg hPos
  have hM := native_neck_seed_gives_relative_concentration u σ x hd hRel hMass
  have hM' : ∀ s > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball 0 s,
      affineDensityPullback (((0 : ℝ) : ℂ) + x n) (d n) (continuationBubbleComplexDensity (u (σ n))) z := by
    simpa only [Complex.ofReal_zero,zero_add] using hM
  obtain ⟨τ,c,ε,R,hτ,hστ,hc,hε,hε₀,ha,hs,hR,hsR,hGrad⟩ :=
    exists_normalized_native_descendant_of_parent_concentration u hσ (fun _ ↦ 0) x
      (fun n ↦ (hd n).ne') hd₀ (g := g) (fun n ↦ originalEmbeddedBubbleGraph_smooth he'.contMDiff (u n))
      0 hη hC hB (Eventually.of_forall fun n z _ ↦ hBer (σ n) _) hM'
  have hca : Tendsto (fun n ↦ dist (c n) (x (τ n)) / d (τ n)) atTop (𝓝 0) := by
    have h := ha.norm
    rw [norm_zero] at h
    refine h.congr fun n ↦ ?_
    rw [norm_div,Complex.ofReal_zero,zero_add,norm_real,Real.norm_eq_abs,abs_of_pos (hd (τ n))]
    simp only [d,dist_eq_norm]
  have hsc : Tendsto (fun n ↦ ε n / d (τ n)) atTop (𝓝 0) := by
    exact hs.congr fun n ↦ by rw [abs_of_pos (hd (τ n))]
  have hsRc : Tendsto (fun n ↦ ε n*R n / d (τ n)) atTop (𝓝 0) := by
    exact hsR.congr fun n ↦ by rw [abs_of_pos (hd (τ n))]
  have hSep := neck_child_separated_from_inner (fun n ↦ hd (τ n))
    (fun n ↦ (hε n).ne') hca (hInner.comp hτ.tendsto_atTop)
    (hsc.congr fun n ↦ by rw [abs_of_pos (hε n)])
  refine ⟨τ,c,ε,R,hτ,hστ,hc,hε,hε₀,hca,hsc,hR,hsRc,?_,hGrad⟩
  exact hSep.congr fun n ↦ by rw [abs_of_pos (hε n)]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_neck_seed_gives_relative_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_neck_seed_gives_relative_concentration

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_normalized_native_neck_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_normalized_native_neck_child
