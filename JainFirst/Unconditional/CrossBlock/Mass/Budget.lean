module

public import JainFirst.Unconditional.CrossBlock.MatchedChain
public import JainFirst.HamiltonianFirstBubbleData
public import JainFirst.NativeStripProfileCore
public import JainFirst.NativeStripShiftMass
public import JainFirst.StableExtraction2Accounting
public import JainFirst.StripBubble2Native
public import JainFirst.StripNativeConcentration
public import Mathlib.Topology.Instances.EReal.Lemmas
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Separation

/-!
# The one-sided profile-plus-bubble mass budget of a retained chain

Action `cross-block-bubbles--profile-bubble-mass`, second step (route of record:
`research/agents/cross_block_residual_index/CHAIN_ROUTE_REASSESSMENT.md`, input 2).

A `RetainedProfileChain v` is a nonempty finite family of actual native limit profiles of one strip sequence `v`:
for each level, longitudinal centres `c n`, an actual strip, a finite concentration set, locally uniform
convergence of the translated original maps off the concentration set, and convergence of the original density on
every compact source window off it. The centres escape from each other, consecutive levels share their complete
intermediate chords, and the two exterior chords are the original ones. Stationary levels are allowed.

`RetainedProfileChain.energy_add_area_le`: if the chain is retained on a subsequence of the subsequence of a
`PhysicalFirstBubbleWitness`, then the total energy of the chain plus the actual area of the first bubble is at most
any uniform bound of the original energies. The proof places compact cores of the profiles and the full-area
footprint of the bubble in pairwise disjoint regions of the original source, after passing to a subsequence along
which each centre converges or escapes. Nothing is assumed about the bubble (no attaching class, no neck estimate,
no list of bubbles) and the energy is not assumed to be conserved: the inequality uses only nonnegativity of the
original density.

Everything in this file is generic in the target: no compactness of the target or of the boundary supports is used.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ### Finitely many centres: converge or escape along one subsequence -/

/-- Along one subsequence, each of finitely many real sequences either converges or tends to infinity in absolute
value. -/
theorem exists_strictMono_tendsto_or_abs_tendsto_atTop {ι : Type*} [Fintype ι] (c : ι → ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
      (∃ γ : ℝ, Tendsto (fun n ↦ c i (φ n)) atTop (𝓝 γ)) ∨
        Tendsto (fun n ↦ |c i (φ n)|) atTop atTop := by
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq (fun n i ↦ (c i n : EReal))
  refine ⟨φ, hφ, fun i ↦ ?_⟩
  have hi : Tendsto (fun n ↦ (c i (φ n) : EReal)) atTop (𝓝 (a i)) := tendsto_pi_nhds.1 ha i
  by_cases ht : a i = ⊤
  · rw [ht] at hi
    exact Or.inr (tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.1 hi))
  by_cases hb : a i = ⊥
  · rw [hb] at hi
    exact Or.inr (tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.1 hi))
  refine Or.inl ⟨(a i).toReal, ?_⟩
  rw [← EReal.coe_toReal ht hb] at hi
  exact EReal.tendsto_coe.1 hi

/-! ### The literal first-bubble footprint -/

namespace PhysicalFirstBubbleComponentFacts

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M}

theorem continuous_chart (q : PhysicalFirstBubbleComponent L J) (upper : Bool) (c : ℂ) (ε : ℝ) :
    Continuous (q.chart upper c ε) := by
  rcases q with s | d
  · exact continuous_const.add (continuous_id.const_smul ε)
  · cases upper
    · exact continuous_const.add (continuous_id.const_smul ε)
    · exact continuous_const.sub (continuous_id.const_smul ε)

theorem dist_chart (q : PhysicalFirstBubbleComponent L J) (upper : Bool) (c : ℂ) (ε : ℝ) (z : ℂ) :
    dist (q.chart upper c ε z) c = |ε| * ‖z‖ := by
  cases q <;> cases upper <;>
    simp [PhysicalFirstBubbleComponent.chart, dist_eq_norm, Real.norm_eq_abs]

theorem isClosed_locus (q : PhysicalFirstBubbleComponent L J) : IsClosed q.locus := by
  cases q
  · exact isClosed_univ
  · exact isClosed_le continuous_const Complex.continuous_im

/-- The literal full-area footprint of a first bubble is compact. -/
theorem isCompact_footprint (q : PhysicalFirstBubbleComponent L J) (upper : Bool) (c : ℂ) (ε ρ : ℝ) :
    IsCompact (q.chart upper c ε '' (q.locus ∩ closedBall 0 ρ)) :=
  ((isCompact_closedBall (0 : ℂ) ρ).inter_left (isClosed_locus q)).image (continuous_chart q upper c ε)

end PhysicalFirstBubbleComponentFacts

open PhysicalFirstBubbleComponentFacts

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}

/-- The retained full-area footprint lies eventually in every fixed ball about the attaching point. -/
theorem firstBubble_eventually_footprint_subset_ball {u : ℕ → Strip P x y} {e : M → W}
    {upper : Bool} {z₀ : ℂ} {bound : ℝ} (w : PhysicalFirstBubbleWitness u e upper z₀ bound)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, w.component.chart upper (w.center n) (w.scale n) ''
      (w.component.locus ∩ closedBall 0 ((n : ℝ) + 1)) ⊆ ball z₀ r := by
  have hsmall : Tendsto (fun n ↦ |w.scale n| * ((n : ℝ) + 1) + dist (w.center n) z₀)
      atTop (𝓝 0) := by
    simpa only [add_zero] using w.shrinking.add
      (tendsto_iff_dist_tendsto_zero.1 w.center_tendsto)
  filter_upwards [hsmall.eventually (gt_mem_nhds hr)] with n hn z hz
  obtain ⟨a, ha, rfl⟩ := hz
  apply mem_ball.2
  calc
    dist (w.component.chart upper (w.center n) (w.scale n) a) z₀ ≤
        dist (w.component.chart upper (w.center n) (w.scale n) a) (w.center n) +
          dist (w.center n) z₀ := dist_triangle _ _ _
    _ ≤ |w.scale n| * ((n : ℝ) + 1) + dist (w.center n) z₀ := by
      rw [dist_chart]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.1 ha.2) (abs_nonneg _)) le_rfl
    _ < r := hn

/-! ### Retained native profiles -/

/-- **An actual native limit profile** of the strip sequence `v` at the longitudinal centres `c`: an actual strip of
the same datum and supports, with its own complete chords, a finite set of concentration points in the closed
strip, locally uniform convergence of the translated original maps away from the concentration points, and
convergence of the original density on every compact window away from them. The profile may be stationary. -/
structure RetainedProfile (v : ℕ → Strip P x y) (c : ℕ → ℝ) where
  /-- The input chord of the profile. -/
  input : HamiltonianChord P L₀ L₁
  /-- The output chord of the profile. -/
  output : HamiltonianChord P L₀ L₁
  /-- The actual limiting strip. -/
  strip : Strip P input output
  /-- The concentration points, in the translated source coordinates. -/
  concentration : Finset ℂ
  concentration_subset : ↑concentration ⊆ complexStrip
  /-- The translated original maps converge to the profile away from the concentration points. -/
  convergence : TendstoLocallyUniformlyOn (fun n ↦ ((v n).longitudinalShift (c n)).complexMap)
    strip.complexMap atTop (complexStrip \ ↑concentration)
  /-- The original density converges on every compact window away from the concentration points. -/
  compact_mass : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑concentration →
    Tendsto (fun n ↦ ∫ z in affineFootprint (c n : ℂ) 1 K, (v n).complexDensity z)
      atTop (𝓝 (∫ z in K, strip.complexDensity z))

/-- **A retained chain of actual native limit profiles** of one strip sequence `v` from `x` to `y`: finitely many
(at least one) profiles at mutually escaping centres, with equality of the complete intermediate chords and the two
original exterior chords. Stationary levels are allowed. -/
structure RetainedProfileChain (v : ℕ → Strip P x y) where
  /-- The number of levels is `length + 1`. -/
  length : ℕ
  /-- The longitudinal centres of the levels. -/
  center : Fin (length + 1) → ℕ → ℝ
  /-- The levels. -/
  profile : ∀ i, RetainedProfile v (center i)
  /-- Distinct levels escape from each other. -/
  separated : ∀ i j, i ≠ j → Tendsto (fun n ↦ |center i n - center j n|) atTop atTop
  /-- Consecutive levels share their complete intermediate chord. -/
  matched : ∀ i : Fin length, (profile i.castSucc).input = (profile i.succ).output
  /-- The first level ends at the original output chord. -/
  output_eq : (profile 0).output = y
  /-- The last level starts at the original input chord. -/
  input_eq : (profile (Fin.last length)).input = x

namespace RetainedProfileChain

variable {v : ℕ → Strip P x y}

/-- The retained chain as a matched chain of actual strips with the original exterior chords. -/
def toMatchedChain (c : RetainedProfileChain v) : MatchedChain P L₀ L₁ x y where
  length := c.length
  inputs i := (c.profile i).input
  outputs i := (c.profile i).output
  level i := (c.profile i).strip
  matched := c.matched
  output_eq := c.output_eq
  input_eq := c.input_eq

theorem toMatchedChain_energy (c : RetainedProfileChain v) :
    c.toMatchedChain.energy = ∑ i, (c.profile i).strip.energy := rfl

end RetainedProfileChain

/-! ### Compact cores -/

private theorem stripProfileCore_subset_closedBall (Z : Finset ℂ) (R r : ℝ) :
    stripProfileCore Z R r ⊆ closedBall 0 (R + 1) := by
  intro z hz
  have hi : z.im ∈ Icc (0 : ℝ) 1 := hz.1.1
  have hR : |z.re| ≤ R := hz.1.2
  exact mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add hR (by simpa only [abs_of_nonneg hi.1] using hi.2)))

/-- A compact core of one retained profile: it avoids the concentration points, carries all but `ε` of the profile
energy, and its footprint is eventually disjoint from a fixed small ball about the given point `z₀`, along a
subsequence on which the centre converges or escapes. -/
theorem RetainedProfile.exists_core {v : ℕ → Strip P x y} {c : ℕ → ℝ} (p : RetainedProfile v c)
    {φ : ℕ → ℕ}
    (hdich : (∃ γ : ℝ, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 γ)) ∨
      Tendsto (fun n ↦ |c (φ n)|) atTop atTop)
    (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℂ, ∃ R : ℝ, ∃ ρ > (0 : ℝ), IsCompact K ∧ K ⊆ complexStrip \ ↑p.concentration ∧
      K ⊆ closedBall 0 R ∧ p.strip.energy - ε < ∫ z in K, p.strip.complexDensity z ∧
      ∀ᶠ m in atTop, Disjoint (affineFootprint (c (φ m) : ℂ) 1 K) (ball z₀ ρ) := by
  classical
  have hcore (Z : Finset ℂ) : ∃ k : ℕ, p.strip.energy - ε <
      ∫ z in stripProfileCore Z ((k : ℝ) + 1) (1 / ((k : ℝ) + 1)), p.strip.complexDensity z :=
    ((tendsto_stripProfileCore_energy p.strip Z
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually
        (lt_mem_nhds (sub_lt_self _ hε))).exists
  rcases hdich with ⟨γ, hγ⟩ | hesc
  · let Z : Finset ℂ := p.concentration ∪ {z₀ - (γ : ℂ)}
    obtain ⟨k, hk⟩ := hcore Z
    set r : ℝ := 1 / ((k : ℝ) + 1) with hr_def
    have hr : 0 < r := by positivity
    refine ⟨stripProfileCore Z ((k : ℝ) + 1) r, (k : ℝ) + 1 + 1, r / 2, half_pos hr,
      isCompact_stripProfileCore _ _ _, ?_, stripProfileCore_subset_closedBall _ _ _, hk, ?_⟩
    · intro z hz
      obtain ⟨h₁, h₂⟩ := stripProfileCore_subset_punctured hr hz
      exact ⟨h₁, fun hm ↦ h₂ (by simp [Z, hm])⟩
    · filter_upwards [hγ.eventually (Metric.ball_mem_nhds γ (half_pos hr))] with m hm
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hball
      have hfar : r ≤ dist z (z₀ - (γ : ℂ)) := hz.2 _ (by simp [Z])
      have hb : dist ((c (φ m) : ℂ) + (1 : ℝ) • z) z₀ < r / 2 := mem_ball.1 hball
      have hc : dist (γ : ℂ) (c (φ m) : ℂ) < r / 2 := by
        rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, dist_comm]
        exact mem_ball.1 hm
      have htri : dist z (z₀ - (γ : ℂ)) ≤
          dist ((c (φ m) : ℂ) + (1 : ℝ) • z) z₀ + dist (γ : ℂ) (c (φ m) : ℂ) := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        calc
          ‖z - (z₀ - (γ : ℂ))‖ = ‖((c (φ m) : ℂ) + (1 : ℝ) • z - z₀) + ((γ : ℂ) - c (φ m))‖ := by
            congr 1
            rw [one_smul]
            ring
          _ ≤ _ := norm_add_le _ _
      linarith
  · obtain ⟨k, hk⟩ := hcore p.concentration
    set r : ℝ := 1 / ((k : ℝ) + 1) with hr_def
    have hr : 0 < r := by positivity
    refine ⟨stripProfileCore p.concentration ((k : ℝ) + 1) r, (k : ℝ) + 1 + 1, 1, one_pos,
      isCompact_stripProfileCore _ _ _, stripProfileCore_subset_punctured hr,
      stripProfileCore_subset_closedBall _ _ _, hk, ?_⟩
    filter_upwards [hesc.eventually (eventually_gt_atTop ((k : ℝ) + 1 + 1 + ‖z₀‖ + 1))] with m hm
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hball
    have hb : dist ((c (φ m) : ℂ) + (1 : ℝ) • z) z₀ < 1 := mem_ball.1 hball
    have hz' : ‖z‖ ≤ (k : ℝ) + 1 + 1 :=
      mem_closedBall_zero_iff.1 (stripProfileCore_subset_closedBall _ _ _ hz)
    have hnorm : ‖(c (φ m) : ℂ)‖ = |c (φ m)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖(c (φ m) : ℂ)‖ ≤ dist ((c (φ m) : ℂ) + (1 : ℝ) • z) z₀ + ‖z‖ + ‖z₀‖ := by
      rw [dist_eq_norm]
      calc
        ‖(c (φ m) : ℂ)‖ = ‖((c (φ m) : ℂ) + (1 : ℝ) • z - z₀) + (-z) + z₀‖ := by
          congr 1
          rw [one_smul]
          ring
        _ ≤ ‖(c (φ m) : ℂ) + (1 : ℝ) • z - z₀‖ + ‖-z‖ + ‖z₀‖ := norm_add₃_le
        _ = _ := by rw [norm_neg]
    linarith

/-! ### The budget -/

/-- **The one-sided profile-plus-concentration budget.** Let `c` be a retained chain of actual native profiles of
the strip sequence `v`, and suppose that the original density of `v` concentrates at the source point `z₀` with
local cost `κ`: every fixed ball about `z₀` eventually carries more than any number below `κ`. Then the total energy
of the chain plus `κ` is at most every uniform bound of the energies of `v`. Neither energy conservation nor any
information on the bubbles at `z₀` is used; the inequality uses only nonnegativity of the original density. -/
theorem RetainedProfileChain.energy_add_cost_le {v : ℕ → Strip P x y} (c : RetainedProfileChain v)
    {z₀ : ℂ} {κ : ℝ}
    (hLocal : ∀ r > (0 : ℝ), ∀ C < κ, ∀ᶠ n in atTop,
      C < ∫ w in ball z₀ r ∩ complexStrip, (v n).complexDensity w)
    {B : ℝ} (hB : ∀ n, (v n).energy ≤ B) :
    c.toMatchedChain.energy + κ ≤ B := by
  classical
  rw [RetainedProfileChain.toMatchedChain_energy]
  set N := c.length
  obtain ⟨φ, hφ, hdich⟩ := exists_strictMono_tendsto_or_abs_tendsto_atTop c.center
  apply le_of_forall_pos_lt_add
  intro δ hδ
  set ε : ℝ := δ / (2 * ((N : ℝ) + 1) + 1) with hε_def
  have hden : 0 < 2 * ((N : ℝ) + 1) + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε * (2 * ((N : ℝ) + 1) + 1) = δ := div_mul_cancel₀ δ hden.ne'
  choose K R ρ hρ hKc hKsub hKball hKmass hKdisj using
    fun i ↦ (c.profile i).exists_core (hdich i) z₀ hε
  -- one common radius about the concentration point
  set ρ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ with hρ₀_def
  have hρ₀ : 0 < ρ₀ := (Finset.lt_inf'_iff _).2 fun i _ ↦ hρ i
  have hρ₀le (i : Fin (N + 1)) : ρ₀ ≤ ρ i := Finset.inf'_le _ (Finset.mem_univ i)
  -- eventual statements along the subsequence `φ`
  have hMass (i : Fin (N + 1)) : ∀ᶠ m in atTop,
      (∫ z in K i, (c.profile i).strip.complexDensity z) - ε <
        ∫ z in affineFootprint (c.center i (φ m) : ℂ) 1 (K i), (v (φ m)).complexDensity z :=
    (((c.profile i).compact_mass (K i) (hKc i) (hKsub i)).comp hφ.tendsto_atTop).eventually
      (lt_mem_nhds (sub_lt_self _ hε))
  have hConc : ∀ᶠ m in atTop, κ - ε <
      ∫ z in ball z₀ ρ₀ ∩ complexStrip, (v (φ m)).complexDensity z :=
    hφ.tendsto_atTop.eventually (hLocal ρ₀ hρ₀ (κ - ε) (sub_lt_self _ hε))
  have hSep (i j : Fin (N + 1)) : ∀ᶠ m in atTop, i ≠ j →
      Disjoint (affineFootprint (c.center i (φ m) : ℂ) 1 (K i))
        (affineFootprint (c.center j (φ m) : ℂ) 1 (K j)) := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    filter_upwards [((c.separated i j hij).comp hφ.tendsto_atTop).eventually
      (eventually_gt_atTop (R i + R j))] with m hm _
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have ha' : ‖a‖ ≤ R i := mem_closedBall_zero_iff.1 (hKball i ha)
    have hb' : ‖b‖ ≤ R j := mem_closedBall_zero_iff.1 (hKball j hb)
    have heq : ((c.center i (φ m) - c.center j (φ m) : ℝ) : ℂ) = b - a := by
      push_cast
      simp only [one_smul] at hab
      linear_combination (-1 : ℂ) * hab
    have hlt : R i + R j < |c.center i (φ m) - c.center j (φ m)| := hm
    have hle : |c.center i (φ m) - c.center j (φ m)| ≤ R i + R j := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
      calc
        ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ R j + R i := add_le_add hb' ha'
        _ = R i + R j := add_comm _ _
    exact hlt.not_ge hle
  have hAll : ∀ᶠ m in atTop,
      (∀ i, (∫ z in K i, (c.profile i).strip.complexDensity z) - ε <
        ∫ z in affineFootprint (c.center i (φ m) : ℂ) 1 (K i), (v (φ m)).complexDensity z) ∧
      κ - ε < ∫ z in ball z₀ ρ₀ ∩ complexStrip, (v (φ m)).complexDensity z ∧
      (∀ i, Disjoint (affineFootprint (c.center i (φ m) : ℂ) 1 (K i)) (ball z₀ (ρ i))) ∧
      (∀ i j, i ≠ j → Disjoint (affineFootprint (c.center i (φ m) : ℂ) 1 (K i))
        (affineFootprint (c.center j (φ m) : ℂ) 1 (K j))) :=
    (eventually_all.2 hMass).and (hConc.and
      ((eventually_all.2 hKdisj).and (eventually_all.2 fun i ↦ eventually_all.2 (hSep i))))
  obtain ⟨m, hmMass, hmConc, hmDisj, hmSep⟩ := hAll.exists
  -- the disjoint family of original source regions
  let S : Option (Fin (N + 1)) → Set ℂ
    | none => ball z₀ ρ₀ ∩ complexStrip
    | some i => affineFootprint (c.center i (φ m) : ℂ) 1 (K i)
  have hSmeas (o : Option (Fin (N + 1))) : MeasurableSet (S o) := by
    cases o with
    | none => exact measurableSet_ball.inter isClosed_complexStrip.measurableSet
    | some i => exact measurableSet_affineFootprint (hKc i) _ _
  have hBi (i : Fin (N + 1)) : Disjoint (ball z₀ ρ₀ ∩ complexStrip)
      (affineFootprint (c.center i (φ m) : ℂ) 1 (K i)) :=
    ((hmDisj i).mono_right (ball_subset_ball (hρ₀le i))).symm.mono_left inter_subset_left
  have hSdisj : Pairwise (Disjoint on S) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some j => exact hBi j
    | some i =>
      cases b with
      | none => exact (hBi i).symm
      | some j => exact hmSep i j fun h ↦ hab (congrArg some h)
  have hTotal := StableExtraction.sum_setIntegral_le_total_of_disjoint (D := univ) MeasurableSet.univ
    (v (φ m)).integrable_complexDensity.integrableOn
    (fun z _ ↦ (v (φ m)).complexDensity_nonneg z) hSmeas (fun _ ↦ subset_univ _) hSdisj
  rw [setIntegral_univ, (v (φ m)).integral_complexDensity, Fintype.sum_option] at hTotal
  have hProfiles : (∑ i, ((c.profile i).strip.energy - 2 * ε)) ≤
      ∑ i, ∫ z in affineFootprint (c.center i (φ m) : ℂ) 1 (K i), (v (φ m)).complexDensity z := by
    apply Finset.sum_le_sum
    intro i _
    linarith [hmMass i, hKmass i]
  have hConst : (∑ i : Fin (N + 1), ((c.profile i).strip.energy - 2 * ε)) =
      (∑ i, (c.profile i).strip.energy) - ((N : ℝ) + 1) * (2 * ε) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hEn := hB (φ m)
  change (∫ z in ball z₀ ρ₀ ∩ complexStrip, (v (φ m)).complexDensity z) +
      ∑ i, (∫ z in affineFootprint (c.center i (φ m) : ℂ) 1 (K i), (v (φ m)).complexDensity z) ≤
        (v (φ m)).energy at hTotal
  nlinarith [hProfiles, hConst, hmConc, hTotal, hEn, hεδ]

/-- A local cost of the original sequence is inherited by every subsequence. -/
theorem localCost_comp {u : ℕ → Strip P x y} {z₀ : ℂ} {κ : ℝ}
    (hLocal : ∀ r > (0 : ℝ), ∀ C < κ, ∀ᶠ n in atTop,
      C < ∫ w in ball z₀ r ∩ complexStrip, (u n).complexDensity w)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∀ r > (0 : ℝ), ∀ C < κ, ∀ᶠ n in atTop,
      C < ∫ w in ball z₀ r ∩ complexStrip, (u (ψ n)).complexDensity w :=
  fun r hr C hC ↦ hψ.eventually (hLocal r hr C hC)

/-- The full-area footprint of a physical first-bubble witness gives the local cost `area` on the witness
subsequence. -/
theorem firstBubble_localCost {u : ℕ → Strip P x y} {e : M → W} {upper : Bool}
    {z₀ : ℂ} {bound : ℝ} (w : PhysicalFirstBubbleWitness u e upper z₀ bound) :
    ∀ r > (0 : ℝ), ∀ C < w.component.area form, ∀ᶠ n in atTop,
      C < ∫ z in ball z₀ r ∩ complexStrip, (u (w.sub n)).complexDensity z := by
  intro r hr C hC
  filter_upwards [w.full_mass.eventually (lt_mem_nhds hC),
    firstBubble_eventually_footprint_subset_ball w hr] with n hn hsub
  have hle := setIntegral_mono_set (u (w.sub n)).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u (w.sub n)).complexDensity_nonneg) (Eventually.of_forall hsub)
  rw [native_mass_inter_strip _ measurableSet_ball] at hle
  exact hn.trans_le hle

/-- **The budget with a physical first-bubble witness.** If the chain is retained on a further subsequence of the
witness subsequence, the total energy of the chain plus the actual area of the first bubble is at most every
uniform bound of the original energies. -/
theorem RetainedProfileChain.energy_add_area_le {u : ℕ → Strip P x y} {e : M → W} {upper : Bool}
    {z₀ : ℂ} {bound : ℝ} (w : PhysicalFirstBubbleWitness u e upper z₀ bound)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (c : RetainedProfileChain (fun n ↦ u (w.sub (τ n))))
    {B : ℝ} (hB : ∀ n, (u n).energy ≤ B) :
    c.toMatchedChain.energy + w.component.area form ≤ B :=
  c.energy_add_cost_le
    (fun r hr C hC ↦ hτ.tendsto_atTop.eventually (firstBubble_localCost w r hr C hC))
    (fun n ↦ hB (w.sub (τ n)))

end JainFirst.Unconditional.CrossBlock
