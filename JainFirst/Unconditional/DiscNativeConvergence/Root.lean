module

public import JainFirst.Unconditional.DiscNativeConvergence.Gauges
public import JainFirst.Unconditional.NativeStripConvergence.Centres
import JainFirst.Floer.V4.Cards.NodesDomains

/-!
# Disc native convergence, R: the root gauge is a near translation

Blueprint action `collar-coverage--disc-native-convergence`.

From the gauge data `FaceGaugeData` of native convergence to a disc face whose root flag is the
boundary point `unaryFullStripChart canonicalDomain (0, t₀)` (`t₀ ∈ {0, 1}`):

* `eventually_root_side_value`, `eventually_root_value`: side points of the root off the flag go to real
  points of the sign of their side, and every other point of the closed strip to the closed upper
  half-plane, in the half-plane matrix `levelMatrix` of the root gauge;
* `root_natural_ends`: when the two labels differ, the external ends are the natural ones (the swap is
  excluded by `not_far_zero_shift`, with test points of strip length `1` and `2`, off the flag);
* `root_nearIdentity`: the root gauge is the strip translation by `c m` followed by a Möbius map
  `w ↦ (w + p m)/(q m w + 1)` with `p m, q m → 0` (the published `exists_nearIdentity`).
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O} {z : D.Generators a b} {rootLim : ℂ → M} {flag : ℂ} {l : O} {discLim : ℂ → M}
  {area : ℝ} {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z}
  {r₀ r₁ : ℕ → SphereAutomorphism} {t₀ : ℝ}

theorem boundaryTime_mem_closedStrip (ht₀ : t₀ = 0 ∨ t₀ = 1) : ((0 : ℝ), t₀) ∈ closedStrip := by
  change t₀ ∈ Icc (0 : ℝ) 1
  rcases ht₀ with rfl | rfl <;> norm_num

/-- A strip point other than the flag is read off the flag. -/
theorem chart_ne_flag (hflag : flag = unaryFullStripChart canonicalDomain (0, t₀))
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hpn : p ≠ (0, t₀)) :
    unaryFullStripChart canonicalDomain p ≠ flag := by
  rw [hflag]
  exact fun h ↦ hpn ((unaryFullStripChart_bijOn canonicalDomain).injOn hp
    (boundaryTime_mem_closedStrip ht₀) h)

/-- A strip point other than the flag is read in the root smooth locus. -/
theorem chart_mem_rootLocus (hflag : flag = unaryFullStripChart canonicalDomain (0, t₀))
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hpn : p ≠ (0, t₀)) :
    unaryFullStripChart canonicalDomain p ∈ closedDisc ∩ rootOpen flag := by
  have hs := (unaryFullStripChart_bijOn canonicalDomain).mapsTo hp
  exact ⟨hs.1, hs.2, chart_ne_flag hflag ht₀ hp hpn⟩

/-- **Side values of the root gauge.** -/
theorem eventually_root_side_value
    (hG : FaceGaugeData (I := I) rootLim flag l discLim area u r₀ r₁)
    (hflag : flag = unaryFullStripChart canonicalDomain (0, t₀)) (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (j : Fin 2) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hside : unaryFullStripChart canonicalDomain p ∈ canonicalDomain.side j) (hpn : p ≠ (0, t₀)) :
    ∀ᶠ m in atTop, ∃ (j' : Fin 2) (x : ℝ),
      FloerGeometry.sideLabels ![a, b] j' = FloerGeometry.sideLabels ![a, b] j ∧
      levelMatrix (u m).val.1 canonicalDomain (r₀ m) • ((stripExp p.1 p.2 : ℂ) : OnePoint ℂ) =
        ((x : ℂ) : OnePoint ℂ) ∧ (j' = 0 → 0 < x) ∧ (j' = 1 → x < 0) := by
  set w := unaryFullStripChart canonicalDomain p
  filter_upwards [hG.rootSide j w hside (chart_ne_flag hflag ht₀ hp hpn)] with m hm
  obtain ⟨j', hj', hmem⟩ := hm
  have hfin : r₀ m (w : OnePoint ℂ) = (affineRead (r₀ m) w : OnePoint ℂ) := by
    cases hr : r₀ m (w : OnePoint ℂ) with
    | infty =>
      exfalso
      have h0 : affineRead (r₀ m) w = 0 := by simp only [affineRead, hr]; rfl
      exact side_ne_zero _ j' hmem h0
    | coe z' => simp only [affineRead, hr]; rfl
  obtain ⟨x, hx, hx0, hx1⟩ := side_upper (u m).val.1 j' hmem
  refine ⟨j', x, hj', ?_, hx0, hx1⟩
  rw [levelMatrix_smul, upperGL_smul_stripExp _ hp, hfin, hx]

/-- **Values of the root gauge in the closed upper half-plane.** -/
theorem eventually_root_value
    (hG : FaceGaugeData (I := I) rootLim flag l discLim area u r₀ r₁)
    (hflag : flag = unaryFullStripChart canonicalDomain (0, t₀)) (ht₀ : t₀ = 0 ∨ t₀ = 1)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hpn : p ≠ (0, t₀)) :
    ∀ᶠ m in atTop, ∃ ζ : ℂ,
      levelMatrix (u m).val.1 canonicalDomain (r₀ m) • ((stripExp p.1 p.2 : ℂ) : OnePoint ℂ) =
        (ζ : OnePoint ℂ) ∧ 0 ≤ ζ.im := by
  have h := hG.rootLanding {unaryFullStripChart canonicalDomain p} isCompact_singleton
    (singleton_subset_iff.2 (chart_mem_rootLocus hflag ht₀ hp hpn))
  filter_upwards [h] with m hm
  obtain ⟨z', hz', hze⟩ := hm _ rfl
  have hval : levelMatrix (u m).val.1 canonicalDomain (r₀ m) • ((stripExp p.1 p.2 : ℂ) : OnePoint ℂ) =
      (upperGL (u m).val.1)⁻¹ • (z' : OnePoint ℂ) := by
    rw [levelMatrix_smul, upperGL_smul_stripExp _ hp, ← hze]
  have hfin : ∃ ζ : ℂ, (upperGL (u m).val.1)⁻¹ • (z' : OnePoint ℂ) = (ζ : OnePoint ℂ) := by
    cases hc : (upperGL (u m).val.1)⁻¹ • (z' : OnePoint ℂ) with
    | infty =>
      exfalso
      rw [inv_smul_eq_iff, upperGL_smul_infty] at hc
      exact hz'.2 ⟨0, (OnePoint.coe_injective hc).symm⟩
    | coe ζ => exact ⟨ζ, rfl⟩
  obtain ⟨ζ, hζ⟩ := hfin
  refine ⟨ζ, hval.trans hζ, upperGL_im_nonneg (u m).val.1 ?_⟩
  rw [← hζ, smul_inv_smul]
  exact ⟨z', hz', rfl⟩

theorem mem_closedStrip_of_time {s t : ℝ} (ht : t = 0 ∨ t = 1 ∨ t = 1 / 2) :
    (s, t) ∈ closedStrip := by
  change t ∈ Icc (0 : ℝ) 1
  rcases ht with rfl | rfl | rfl <;> norm_num

/-- **The external ends are the natural ones** when the two labels differ. -/
theorem root_natural_ends (hab : a ≠ b)
    (hG : FaceGaugeData (I := I) rootLim flag l discLim area u r₀ r₁)
    (hflag : flag = unaryFullStripChart canonicalDomain (0, t₀)) (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    Tendsto (fun m ↦ (r₀ m).symm ((u m).val.1.puncture 0 : OnePoint ℂ)) atTop
        (𝓝 (canonicalDomain.puncture 0 : OnePoint ℂ)) ∧
      Tendsto (fun m ↦ (r₀ m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
        (𝓝 (canonicalDomain.puncture 1 : OnePoint ℂ)) := by
  rcases hG.ends with h | hsw
  · exact h
  exfalso
  have hfar := eventually_norm_gt_of_tendsto_infty (tendsto_levelMatrix_inv_zero_infty hsw) 1
  have hne : ∀ s : ℝ, s ≠ 0 → ∀ t : ℝ, (s, t) ≠ ((0 : ℝ), t₀) := fun s hs t h ↦
    hs (congrArg Prod.fst h)
  have e₁ := eventually_root_side_value hG hflag ht₀ 0 (mem_closedStrip_of_time (s := 1) (Or.inr (Or.inl rfl)))
    (unaryFullStripChart_sides canonicalDomain 1).2 (hne 1 one_ne_zero 1)
  have e₂ := eventually_root_side_value hG hflag ht₀ 1 (mem_closedStrip_of_time (s := 1) (Or.inl rfl))
    (unaryFullStripChart_sides canonicalDomain 1).1 (hne 1 one_ne_zero 0)
  have e₃ := eventually_root_side_value hG hflag ht₀ 0 (mem_closedStrip_of_time (s := 2) (Or.inr (Or.inl rfl)))
    (unaryFullStripChart_sides canonicalDomain 2).2 (hne 2 two_ne_zero 1)
  have e₄ := eventually_root_value hG hflag ht₀ (mem_closedStrip_of_time (s := 1) (Or.inr (Or.inr rfl)))
    (hne 1 one_ne_zero (1 / 2))
  obtain ⟨m, hm₁, hm₂, hm₃, hm₄, hmf⟩ := (e₁.and (e₂.and (e₃.and (e₄.and hfar)))).exists
  obtain ⟨j₁, x₁, hl₁, h₁, hs₁, -⟩ := hm₁
  obtain ⟨j₂, x₂, hl₂, h₂, -, hs₂⟩ := hm₂
  obtain ⟨-, x₃, -, h₃, -⟩ := hm₃
  obtain ⟨ζ, hζ, hζim⟩ := hm₄
  obtain rfl := sideLabels_injective_of_ne hab hl₁
  obtain rfl := sideLabels_injective_of_ne hab hl₂
  exact not_far_zero_shift (h := levelMatrix (u m).val.1 canonicalDomain (r₀ m)) (y₃ := x₃)
    (hs₁ rfl) (hs₂ rfl) h₁ h₂ h₃ hζ hζim hmf

/-- **The root gauge is a near translation**: for lengths `c m` and real `p m, q m → 0`,
`(levelMatrix …)⁻¹ * shiftGL (c m)` acts as `w ↦ (w + p m)/(q m w + 1)`. -/
theorem root_nearIdentity (hab : a ≠ b)
    (hG : FaceGaugeData (I := I) rootLim flag l discLim area u r₀ r₁)
    (hflag : flag = unaryFullStripChart canonicalDomain (0, t₀)) (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ∃ c p q : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ w : ℂ,
        ((levelMatrix (u m).val.1 canonicalDomain (r₀ m))⁻¹ * shiftGL (c m)) • (w : OnePoint ℂ) =
          if (q m : ℂ) * w + 1 = 0 then OnePoint.infty else
            (((w + p m) / (q m * w + 1) : ℂ) : OnePoint ℂ) := by
  obtain ⟨h0, h1⟩ := root_natural_ends hab hG hflag ht₀
  have hne : ∀ s : ℝ, s ≠ 0 → ∀ t : ℝ, (s, t) ≠ ((0 : ℝ), t₀) := fun s hs t h ↦
    hs (congrArg Prod.fst h)
  have e₁ := eventually_root_side_value hG hflag ht₀ 0 (mem_closedStrip_of_time (s := 1) (Or.inr (Or.inl rfl)))
    (unaryFullStripChart_sides canonicalDomain 1).2 (hne 1 one_ne_zero 1)
  have e₂ := eventually_root_side_value hG hflag ht₀ 1 (mem_closedStrip_of_time (s := 1) (Or.inl rfl))
    (unaryFullStripChart_sides canonicalDomain 1).1 (hne 1 one_ne_zero 0)
  have e₃ := eventually_root_side_value hG hflag ht₀ 0 (mem_closedStrip_of_time (s := 2) (Or.inr (Or.inl rfl)))
    (unaryFullStripChart_sides canonicalDomain 2).2 (hne 2 two_ne_zero 1)
  have hhalf : ((0 : ℝ), (1 / 2 : ℝ)) ≠ ((0 : ℝ), t₀) := by
    intro h
    have h2 := congrArg Prod.snd h
    rcases ht₀ with rfl | rfl <;> norm_num at h2
  have e₄ := eventually_root_value hG hflag ht₀ (mem_closedStrip_of_time (s := 0) (Or.inr (Or.inr rfl)))
    hhalf
  set e : ℝ := Real.exp (-Real.pi) with he
  have hepos : 0 < e := Real.exp_pos _
  have helt : e < 1 := by
    have h : Real.exp (-Real.pi) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  refine exists_nearIdentity (fun m ↦ levelMatrix (u m).val.1 canonicalDomain (r₀ m))
    (x₁ := e) (x₂ := -e) (x₃ := e * e) (by linarith) (by nlinarith) (by nlinarith) ?_ ?_
    (tendsto_levelMatrix_inv_zero h1) (tendsto_levelMatrix_inv_infty h0)
  · filter_upwards [e₁, e₂, e₃] with m hm₁ hm₂ hm₃
    obtain ⟨_, y₁, _, h₁, _⟩ := hm₁
    obtain ⟨_, y₂, _, h₂, _⟩ := hm₂
    obtain ⟨_, y₃, _, h₃, _⟩ := hm₃
    refine ⟨⟨y₁, ?_⟩, ⟨y₂, ?_⟩, ⟨y₃, ?_⟩⟩
    · rw [← h₁, stripExp_one_one]
    · rw [← h₂, stripExp_one_zero, Complex.ofReal_neg]
    · rw [← h₃, stripExp_two_one, Complex.ofReal_mul]
  · filter_upwards [e₄] with m ⟨ζ, hζ, hζim⟩
    refine ⟨ζ, ?_, hζim⟩
    rw [← hζ, stripExp_zero_half]

end JainFirst.Unconditional.DiscNativeConvergence
