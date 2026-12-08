module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.Anchor
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AnnularArea
public import JainFirst.Pairwise.TrineHeightCriticalChartWindow
public import JainFirst.Pairwise.TrineHeightCriticalChartTransportHamiltonian
public import JainFirst.Pairwise.TrineHeightCriticalNodeSource
public import JainFirst.Pairwise.TrineHeightCriticalNodeConfinement
import all JainFirst.StripBubble3Boundary

/-! No target escape on the actual source insertion annulus. Its local
chart is justified by the first-exit argument, not assumed for the
sequence. The retained map, direction, node, scale and chord are literal. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {E H M F N W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

local notation "HP" => boundaryHalfPlane
local notation "Ann" a:max b:max => {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b}

/-- One fixed outer radius and one normalized core radius work for the
actual sequence. The actual almost complex structure varies with source
time, including the upper-edge reversal. -/
theorem discAnnularRadialClose_in_originalChart
    (hω : form.IsSymplectic) (x : HamiltonianChord D L₀ L₁)
    (u : ℕ → Strip D x x) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {i : N → M} {p : N} (X : ActualBoundaryNeckChart (F := F)
      (chordFlowStraightenedData D hω) upper i p)
    (hp : i p = x.val chordStart)
    (hLabel : range i = if upper then chordFlow D 0 1 ⁻¹' L₁ else L₀)
    {e : M → W} (he : Isometry e) (he' : ContMDiff I 𝓘(ℝ,W) ∞ e)
    (hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop (complexStrip \ {boundaryAffine upper s 1 0}))
    (hShell : let v (n : ℕ) := (chordFlowStraightenedStrip hω (u n)).complexMap ∘
          boundaryAffine upper s 1
      ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ r ∈ Icc (2 * ε n * R) b,
      ∀ a ∈ Ann (2 * ε n * R) b, r / 2 ≤ ‖a‖ → ‖a‖ ≤ r →
      ∀ c ∈ Ann (2 * ε n * R) b, r / 2 ≤ ‖c‖ → ‖c‖ ≤ r →
      dist (v n a) (v n c) < η)
    (hArea : let v (n : ℕ) := (chordFlowStraightenedStrip hω (u n)).complexMap ∘
          boundaryAffine upper s 1
      ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ a b : ℝ,
      2 * ε n * R ≤ a → b < 1 → (∫ z in Ann a b, boundaryAreaDensity form (v n) HP z) < η) :
    ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Ann (2 * ε n * R) b,
        dist ((chordFlowStraightenedStrip hω (u n)).complexMap
          (boundaryAffine upper s 1 z)) (x.val chordStart) < η := by
  intro η hη
  obtain ⟨R₀,hR₀,δ,hδ,C,hC,hChart⟩ := X.exists_physicalBall_middle_estimate he he'
  let r₀ := min R₀ η
  have hr₀ : 0 < r₀ := lt_min hR₀ hη
  let θ := r₀ / 20
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθr : 10 * θ < r₀ := by dsimp [θ]; linarith
  let τ := min (δ / 4) ((θ / C)^2 / 4)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτδ : τ ≤ δ / 4 := min_le_left _ _
  have hτθ : τ ≤ (θ / C)^2 / 4 := min_le_right _ _
  obtain ⟨b₀,hb₀,hb₀half,R₁,hR₁,hShell₀⟩ := hShell θ hθ
  obtain ⟨R₂,hR₂,hArea₀⟩ := hArea τ hτ
  let b := min b₀ (min X.radius (Real.sqrt τ))
  have hb : 0 < b := lt_min hb₀ (lt_min X.radius_pos (Real.sqrt_pos.2 hτ))
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  have hbX : b ≤ X.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hbτ : b ≤ Real.sqrt τ := (min_le_right _ _).trans (min_le_right _ _)
  have hbhalf := hbb₀.trans hb₀half
  have hb1 : b < 1 := hbhalf.trans_lt (by norm_num)
  have hbSq : b^2 ≤ τ := by nlinarith [Real.sq_sqrt hτ.le,Real.sqrt_nonneg τ]
  let R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  have hR₁R : R₁ ≤ R := le_max_left _ _
  have hR₂R : R₂ ≤ R := le_max_right _ _
  have hSmall : ∀ᶠ n in atTop, 2 * ε n * R < b := by
    have H : Tendsto (fun n ↦ 2 * ε n * R) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using (hε₀.const_mul 2).mul_const R
    exact H.eventually_lt_const hb
  have hAnchor := (discOuterAnchorStraightened hω x u upper s hBody hb).eventually
    (ball_mem_nhds _ hθ)
  refine ⟨b,hb,hbhalf,R,hR,?_⟩
  filter_upwards [hShell₀,hArea₀,hSmall,hAnchor] with n hnShell hnArea hnSmall hnAnchor
  let w := chordFlowStraightenedStrip hω (u n)
  let v := w.complexMap ∘ boundaryAffine upper s 1
  let a := 2 * ε n * R
  have ha : 0 < a := by have H := hε n; dsimp [a]; positivity
  have ha₁ : 2 * ε n * R₁ ≤ a :=
    mul_le_mul_of_nonneg_left hR₁R (by have H := hε n; positivity)
  have ha₂ : 2 * ε n * R₂ ≤ a :=
    mul_le_mul_of_nonneg_left hR₂R (by have H := hε n; positivity)
  have hg : Continuous (boundaryAffine upper s 1) := by
    cases upper
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  have hv : Continuous v := w.complexMap_continuous.comp hg
  have hsm : ContMDiffOn 𝓘(ℝ,ℂ) I 3 v (HP ∩ ball 0 1) :=
    (w.boundaryAffine_unit_smooth upper s).of_le (by simp)
  have hCR (z : ℂ) (hz : z ∈ HP ∩ ball 0 1) :
      mfderivWithin 𝓘(ℝ,ℂ) I v HP z Complex.I =
        ((chordFlowStraightenedData D hω).complexStructure.freezeSmooth
          (if upper then 1 - z.im else z.im)) (v z)
          (mfderivWithin 𝓘(ℝ,ℂ) I v HP z (1 : ℂ)) :=
    w.boundaryAffine_unit_equationWithin (fun _ _ ↦ rfl) upper s hz
  have hvL (z : ℂ) (_hz : z ∈ ball (0 : ℂ) 1) (him : z.im = 0) :
      v z ∈ range i := by
    rw [hLabel]
    exact w.boundaryAffine_boundary upper s 1 him
  have hconfine : MapsTo v {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}
      (ball (x.val chordStart) (r₀ / 2)) := by
    apply halfAnnulus_mapsTo_ball_of_shell_and_confined_middle ha hnSmall.le rfl hθ hθr
      hv.continuousOn
    · simpa only [v,w,zero_add,Function.comp_apply] using hnAnchor
    · intro r hr y hy hyr hyr' z hz hzr hzr'
      simp only [sub_zero] at hy hyr hyr' hz hzr hzr'
      exact (hnShell r ⟨ha₁.trans hr.1,hr.2.trans hbb₀⟩
        y ⟨hy.1,ha₁.trans hy.2.1,hy.2.2.trans hbb₀⟩ hyr hyr'
        z ⟨hz.1,ha₁.trans hz.2.1,hz.2.2.trans hbb₀⟩ hzr hzr').le
    · intro r hr hImage y hy z hz
      have hr0 : 0 < r := ha.trans_le hr.1
      let S : Set ℂ := Ann r b
      have hSc : IsClosed S := (isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
      have hSk : IsCompact S := (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset hSc
        (fun v hv ↦ mem_closedBall_zero_iff.2 hv.2.2)
      let massE := ∫ q in S, boundaryAreaDensity form v HP q
      have hi : IntegrableOn (boundaryAreaDensity form v HP) S :=
        chordFlowStraightened_boundaryAffine_unit_area_integrableOn hω (u n) upper s hSk
          (fun v hv ↦ ⟨hv.1,mem_ball_zero_iff.2 (hv.2.2.trans_lt hb1)⟩)
      have hE : massE < τ := hnArea r b (ha₂.trans hr.1) hb1
      have hsmallE : b^2 + massE < δ := by linarith only [hbSq,hE,hτδ,hδ]
      have hImage' : MapsTo v S (ball (i p) R₀) := by
        intro q hq
        rw [hp]
        have H : dist (v q) (x.val chordStart) < r₀ :=
          Metric.mem_ball.1 (hImage (by simpa only [sub_zero] using hq))
        exact Metric.mem_ball.2 (H.trans_le (min_le_left R₀ η))
      have hc := hChart hr0 hb hbX hv hsm hCR hvL hImage' hi hsmallE
        y (by simpa only [sub_zero] using hy) z (by simpa only [sub_zero] using hz)
      have hq : b^2 + massE ≤ (θ / C)^2 := by
        nlinarith only [hbSq,hE,hτθ,sq_nonneg (θ / C)]
      have hsqrt : Real.sqrt (b^2 + massE) ≤ θ / C :=
        (Real.sqrt_le_left (div_nonneg hθ.le hC.le)).2 hq
      have hprod : C * Real.sqrt (b^2 + massE) ≤ θ := by
        simpa only [mul_comm] using (le_div_iff₀ hC).1 hsqrt
      exact hc.trans hprod
  intro z hz
  have hz' : z ∈ {q : ℂ | 0 ≤ q.im ∧ a ≤ ‖q - 0‖ ∧ ‖q - 0‖ ≤ b} := by
    refine ⟨hz.1, ?_, ?_⟩
    · simpa only [a, sub_zero] using hz.2.1
    · simpa only [sub_zero] using hz.2.2
  have H := Metric.mem_ball.1 (hconfine hz')
  exact H.trans ((half_lt_self hr₀).trans_le (min_le_right R₀ η))

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discAnnularRadialClose_in_originalChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discAnnularRadialClose_in_originalChart
