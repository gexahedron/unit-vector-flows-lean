module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients

/-!
# Native value convergence with all shifts retained

Extract a finite concentration set using exactly half of the uniform mass
threshold. Translation of a native map on the whole closed strip preserves
the derivative estimate and every relative ball integral.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationChordEnds ContinuationHomotopySmallEnergy Pairwise.NativeRelativeContinuation
  ContinuationCentralEquationPassage Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low high : Set M} {x y : ℕ → C(ChordInterval,M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "W" => relativeBall

/-- Both eventual smallness and persistent concentration refer to the
original energy, measured in the translated coordinates. -/
def Concentrates
    (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    (s : ℕ → ℝ) (σ : ℕ → ℕ) (Z : Finset R2) (δ B : ℝ) : Prop :=
  (↑Z : Set R2) ⊆ closedStrip ∧ (Z.card : ℝ) * δ ≤ B ∧
  (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
    δ ≤ ∫ q in W z r, continuationDensity (D (σ n)) (u (σ n)).map (q + (s (σ n),0))) ∧
  (∀ z ∈ closedStrip ∩ (Z : Set R2)ᶜ, ∃ r > 0, ∀ᶠ n in atTop,
    (∫ q in W z r, continuationDensity (D (σ n)) (u (σ n)).map (q + (s (σ n),0))) < δ)

def recentered
    (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    (s : ℕ → ℝ) (n : ℕ) : R2 → M :=
  stripMap (compactStripShift (s n) (u n).map)

variable [CompactSpace M]

theorem native_values {i : M → Y} (hi : Isometry i) (hi' : ContMDiff I 𝓘(ℝ,Y) 1 i)
    (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    (s : ℕ → ℝ) {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : ∀ n, (u n).energy ≤ B)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity (D n) (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity (D n) (u n).map q)) :
    ∃ (σ : ℕ → ℕ) (Z : Finset R2) (v : R2 → M), StrictMono σ ∧
      Concentrates u s σ Z (δ/2) B ∧
      TendstoLocallyUniformlyOn (recentered u s ∘ σ) v atTop (closedStrip ∩ (Z : Set R2)ᶜ) ∧
      ∀ Q, IsCompact Q → Q ⊆ closedStrip ∩ (Z : Set R2)ᶜ → ∃ A, ∀ n, ∀ z ∈ Q,
        ‖fderivWithin ℝ (i ∘ recentered u s (σ n)) closedStrip z‖ ≤ A := by
  obtain ⟨τ,Z,hτ,hZ,hcard,hbig,hsmall⟩ :=
    varying_concentration_selection u s (half_pos hδ) hB
  let w := recentered u s ∘ τ
  let d (n : ℕ) (q : R2) := continuationDensity (D (τ n)) (u (τ n)).map (q+(s (τ n),0))
  have hd (n : ℕ) : IntegrableOn (d n) closedStrip :=
    (measurePreserving_closed_native_translate (s (τ n))).integrable_comp_of_integrable
      (continuationDensity_integrable_closed (u (τ n)))
  have hp (n : ℕ) (z : R2) (hz : z ∈ openStrip) : 0 ≤ d n z := by
    apply (u (τ n)).density_nonneg
    change z.2 + 0 ∈ Ioo (0 : ℝ) 1
    rwa [add_zero]
  have hw (n : ℕ) : ContMDiffOn IR I ∞ (w n) closedStrip :=
    (u (τ n)).compactStripShift_smooth (s (τ n))
  have he (n : ℕ) {z : R2} {r : ℝ} (hz : z ∈ closedStrip) (hr : 0 < r) (hr4 : r ≤ 1/4) :
      r ^ 2 + ∫ q in W z r, d n q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, d n q) := by
    dsimp only [d,w,Function.comp_apply,recentered]
    rw [translated_mass,shifted_continuation_ambient_derivative _ _ hi' hz]
    exact hEstimate (τ n) (by change z.2+0 ∈ Icc (0 : ℝ) 1; rwa [add_zero]) hr hr4
  obtain ⟨κ,v,hκ,_,_,hv⟩ := varying_values hi hi' isCompact_univ hδ hC w d hd hp hw
    (fun _ ↦ mapsTo_univ _ _) he Z hsmall
  refine ⟨τ ∘ κ,Z,v,hτ.comp hκ,⟨hZ,hcard,?_,?_⟩,hv,?_⟩
  · intro z hz r hr
    exact hκ.tendsto_atTop.eventually (hbig z hz r hr)
  · intro z hz
    obtain ⟨r,hr,h⟩ := hsmall z hz
    exact ⟨r,hr,hκ.tendsto_atTop.eventually h⟩
  intro Q hQ hQS
  obtain ⟨A,hA⟩ := varying_gradient_compact hi' hδ hC w d hd hp hw he
    hQ (fun _ hz ↦ (hQS hz).1) (fun _ hz ↦ hsmall _ (hQS hz))
  exact ⟨A,fun n ↦ hA (κ n)⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage
