module

public import JainFirst.Floer.V4.PairExistence.StationaryBlockAdaptedChart
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
public import JainFirst.Native.BlockF2CornerParametrix
public import JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Native.BlockF2Decay
import all JainFirst.Native.BlockFEnds

/-!
# Exact native end coefficient decay in the preferred corner norm

A single simultaneous brane chart is normalized to the actual corner frame.
Both geometric strip ends have exponential first-order coefficient decay in
this chart, and its center coefficient is the actual constant corner model.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "V" => CornerCoordinates
local notation "M" => (Fin 3 → UnitSphere)
local notation "Point" => (ℝ × ℝ)
local notation "EndChart" => (PartialDiffeomorph vertexModel 𝓘(ℝ, V) M V ∞)

/-- In a normalized simultaneous brane chart the true coefficient at the
corner is the principal field of the checked constant strip inverse. -/
theorem blockEndChart_structure_center {t : ℝ} (p : Corner t)
    (ψ : EndChart) (hp : p.val ∈ ψ.source) (hzero : ψ p.val = 0)
    (hframe : partialChartFrame ψ p.val hp = cornerFrame p) :
    (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
      cornerPrincipalField p 0 := by
  rw [partialChartStructure_center_of_frame _ ψ hp hzero _ hframe]
  ext v
  rfl

private theorem end_coefficients_in_normalizedChart
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (χ : PartialDiffeomorph vertexModel 𝓘(ℝ, W) M W ∞)
    (ψ : EndChart) {x : M} (hxχ : x ∈ χ.source) (hxψ : x ∈ ψ.source)
    (hχ₀ : χ x = 0) (hψ₀ : ψ x = 0)
    {u : Point → M} (hu : ContMDiffOn 𝓘(ℝ, Point) vertexModel 1 u Floer.closedStrip)
    {ℓ : Filter ℝ} (hlim : Tendsto u (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 x))
    (rate : ℝ → ℝ) (hρ : Tendsto (fun s ↦ Real.exp (rate s)) ℓ (𝓝 0))
    {C : ℝ} (hC : 0 < C) (hχ : ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1,
      ‖χ (u (s, r))‖ + ‖fderivWithin ℝ (χ ∘ u) Floer.closedStrip (s, r)‖ ≤
        C * Real.exp (rate s)) :
    let A := (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph
    let w := ψ ∘ u
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1,
      u (s, r) ∈ ψ.source ∧
      ‖A (w (s, r)) - A 0‖ + ‖fderivWithin ℝ (A ∘ w) Floer.closedStrip (s, r)‖ +
        ‖stripChartZerothOrder A w (s, r)‖ ≤ B * Real.exp (rate s) := by
  have hstrip : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [Floer.closedStrip]
  obtain ⟨L, hL, hLprofile⟩ := StripGluing.exists_exp_end_bound_changeChart χ ψ
    hxχ hxψ hχ₀ hψ₀ (hstrip ▸ hu) hlim hC rate (by rw [hstrip] at hχ; exact hχ)
  let w := ψ ∘ u
  let A := (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph
  have hA : ContDiffAt ℝ 1 A 0 :=
    ((contDiffOn_partialChartStructure (potentialProductStructure (Fin 3)) ψ).of_le (by simp)
      ).contDiffAt (ψ.open_target.mem_nhds (hψ₀ ▸ ψ.map_source hxψ))
  have hwd : ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ w Floer.closedStrip (s, r) ∧
      ‖w (s, r)‖ + ‖fderivWithin ℝ w Floer.closedStrip (s, r)‖ ≤
        L * Real.exp (rate s) := by
    filter_upwards [hLprofile] with s hs
    intro r hr
    refine ⟨?_, ?_⟩
    · apply MDifferentiableWithinAt.differentiableWithinAt
      exact (ψ.mdifferentiableAt (by simp) (hs r hr).1).comp_mdifferentiableWithinAt (s, r)
        (hu.mdifferentiableOn (by simp) (s, r) hr)
    · rw [hstrip]
      exact (hs r hr).2
  obtain ⟨B, hB, hprofile⟩ := exists_stripChart_coefficients_decay_of_C1 A hA w
    (fun s ↦ Real.exp (rate s)) hρ hL hwd
  refine ⟨B, hB, ?_⟩
  filter_upwards [hLprofile, hprofile] with s hs hbound
  exact fun r hr ↦ ⟨(hs r hr).1, hbound r hr⟩

/-- An actual block corner admits one prescribed-norm brane chart in which
both orientations of geometric strips have decaying principal and zeroth-order
jet coefficients, uniformly up to the boundary. -/
theorem exists_normalized_blockEndChart_coefficientDecay {t : ℝ}
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) (p : Corner t) :
    ∃ (ψ : EndChart) (hp : p.val ∈ ψ.source),
      ψ p.val = 0 ∧ partialChartFrame ψ p.val hp = cornerFrame p ∧
      ψ.toOpenPartialHomeomorph.IsImage (vertexTorus t) (lowerCornerPlane p) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine (upperCornerPlane p) ∧
      let A := (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph
      A 0 = cornerPrincipalField p 0 ∧
      ∃ γ > 0, ∀ η : ℝ, 0 < η → η < γ →
        (∀ {output : Chord t} (u : Floer.Strip stripData (cornerChord p) output),
          let w := ψ ∘ stripMap u.map
          ∃ B > 0, ∀ᶠ s in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
            stripMap u.map (s, r) ∈ ψ.source ∧
            ‖A (w (s, r)) - cornerPrincipalField p (s, r)‖ +
              ‖fderivWithin ℝ (A ∘ w) Floer.closedStrip (s, r)‖ +
              ‖stripChartZerothOrder A w (s, r)‖ ≤ B * Real.exp (-(η * s))) ∧
        (∀ {input : Chord t} (u : Floer.Strip stripData input (cornerChord p)),
          let w := ψ ∘ stripMap u.map
          ∃ B > 0, ∀ᶠ s in atBot, ∀ r ∈ Icc (0 : ℝ) 1,
            stripMap u.map (s, r) ∈ ψ.source ∧
            ‖A (w (s, r)) - cornerPrincipalField p (s, r)‖ +
              ‖fderivWithin ℝ (A ∘ w) Floer.closedStrip (s, r)‖ +
              ‖stripChartZerothOrder A w (s, r)‖ ≤ B * Real.exp (η * s)) := by
  obtain ⟨ψ, hp, hzero, hframe, hlo, hhi⟩ := exists_normalized_blockCornerChart ht0 ht p
  obtain ⟨χIn, PIn, hpIn, hzeroIn, _, _, _, _, _, γIn, hγIn, _, hdecayIn⟩ :=
    exists_common_inputC1_chart ht0 ht p
  obtain ⟨χOut, POut, hpOut, hzeroOut, _, _, _, _, _, γOut, hγOut, _, hdecayOut⟩ :=
    exists_common_outputC1_chart ht0 ht p
  have hA₀ := blockEndChart_structure_center p ψ hp hzero hframe
  refine ⟨ψ, hp, hzero, hframe, hlo, hhi, hA₀, min γIn γOut, lt_min hγIn hγOut, ?_⟩
  intro η hη hηγ
  constructor
  · intro output u
    obtain ⟨C, hC, hdec⟩ := hdecayIn u η hη (hηγ.trans_le (min_le_left _ _))
    have hu := u.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hlim := strip_tendsto_atInput u
    change Tendsto (stripMap u.map) _ (𝓝 p.val) at hlim
    have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-(η * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
    have hb := end_coefficients_in_normalizedChart χIn ψ hpIn hp hzeroIn hzero hu hlim
      (fun s ↦ -(η * s)) hρ hC
        (hdec.mono fun s hs r hr => by simpa only [neg_mul] using (hs r hr).2)
    simpa only [hA₀, cornerPrincipalField] using hb
  · intro input u
    obtain ⟨C, hC, hdec⟩ := hdecayOut u η hη (hηγ.trans_le (min_le_right _ _))
    have hu := u.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hlim := strip_tendsto_atOutput u
    change Tendsto (stripMap u.map) _ (𝓝 p.val) at hlim
    have hρ : Tendsto (fun s : ℝ ↦ Real.exp (η * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hη)
    have hb := end_coefficients_in_normalizedChart χOut ψ hpOut hp hzeroOut hzero hu hlim
      (η * ·) hρ hC (hdec.mono fun s hs r hr => (hs r hr).2)
    simpa only [hA₀, cornerPrincipalField] using hb

end JainFirst.Native.Slice.Block
