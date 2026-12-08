module

public import JainFirst.Unconditional.DiscNativeConvergence.Reading
import all JainFirst.StripCompactnessRescaling

/-!
# Disc native convergence: the strip-level reading of native convergence to a disc face

Blueprint action `collar-coverage--disc-native-convergence` ("Read native convergence to a disc face at
strip level").

* `StripDiscReading x upper disc E w` **(the retained reading)**: for nonstationary strips `w m` from the
  chord `x` to `x`, the nodes `node m` and positive scales `scale m → 0`, with
  - `root`: the translated maps `p ↦ w_m (p + node m)` converge to the stationary strip of `x` away from
    the node `i t₀` (`sideNode upper`): values uniformly and every chart derivative within the closed strip,
    on every compact subset of the closed strip off the node (`PuncturedLevels.StripJetConvergesOff`);
  - `disc_conv`: the side-coordinate rescalings `ζ ↦ w_m (rescaledPoint upper (node m) (scale m) ζ)` (the
    published insertion convention of `NativeDiscFacePreglue`) converge to `disc` on the closed upper
    half-plane: values and every chart derivative within it, on every compact subset
    (`HalfPlaneJetConverges`);
  - `energy`: the energies converge to `E`.
* `stripDiscConverges_of_fullConverges` **(the generic reading)**: for a native geometry with the face-building
  inputs, two distinct labels, a stationary-bubble face `f` at a chord `z` and unary configurations `u m`
  from `z` to `z` converging natively (`FullConverges`) to the published building `faceBuildingAt hI f`,
  the published native strips `unaryConfigurationStrip … (u m)` of the configurations, the stationary strip
  at `z`, the side of `f`, the normalized chosen representative of `f` read in the half-plane coordinate
  (`discLimit f ∘ standardCayley`) and the area of that disc form a `StripDiscReading`.
* `nativeDiscReading`: the chosen generic reading. For the required families the retained readings are
  `stageCarrierDiscReading` / `trineCarrierDiscReading` of `Carriers.lean`; consumers use those and do not
  re-choose nodes or scales.

Hypotheses besides the face, the sequence and its convergence: `[CompactSpace M]` and
`TwoPointCharts I M` (native convergence is chartwise only), and `a ≠ b` (both ends of the root are the
same chord, so only the labels of the sides fix the order of the ends). The equation clause of native
convergence is not used. No prefix of the sequence is discarded: the published identification gives a
nonstationary strip for every configuration, and every convergence clause is eventual.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.Unconditional.DiscFaceBuildings JainFirst.StripCompactness
  JainFirst.NativeDiscFacePreglue
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Reading

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- **The strip-level reading of native convergence to a disc face.** For nonstationary strips `w m` of
the strip datum `A` from the chord `x` to `x`: the retained nodes and positive scales tending to zero, the
convergence of the translated maps to the stationary strip of `x` away from the node, the convergence of
the side-coordinate rescalings to `disc`, both with every chart derivative, and the convergence of the
energies to `E`. -/
structure StripDiscReading {A : StripData form} {L₀ L₁ : Set M} (x : HamiltonianChord A L₀ L₁)
    (upper : Bool) (disc : ℂ → M) (E : ℝ) (w : ℕ → {v : Strip A x x // v.Nonstationary}) where
  /-- The nodes: strip lengths of the attaching points. -/
  node : ℕ → ℝ
  /-- The scales of the disc windows. -/
  scale : ℕ → ℝ
  /-- The scales are positive. -/
  scale_pos : ∀ m, 0 < scale m
  /-- The scales tend to zero. -/
  scale_tendsto : Tendsto scale atTop (𝓝 0)
  /-- The translated maps converge to the stationary strip away from the node, with every chart
  derivative within the closed strip. -/
  root : PuncturedLevels.StripJetConvergesOff (I := I) {sideNode upper}
    (fun m p ↦ (w m).val.complexMap (p + (node m : ℂ))) (chordStationaryStrip A x).complexMap
  /-- The side-coordinate rescalings converge to the disc in the half-plane coordinate, with every
  chart derivative within the closed upper half-plane. -/
  disc_conv : HalfPlaneJetConverges I
    (fun m ζ ↦ stripMap (w m).val.map (rescaledPoint upper (node m) (scale m) ζ)) disc
  /-- The energies converge to `E`. -/
  energy : Tendsto (fun m ↦ (w m).val.energy) atTop (𝓝 E)

/-- The strip-level disc convergence: some reading exists. -/
def StripDiscConverges {A : StripData form} {L₀ L₁ : Set M} (x : HamiltonianChord A L₀ L₁)
    (upper : Bool) (disc : ℂ → M) (E : ℝ) (w : ℕ → {v : Strip A x x // v.Nonstationary}) : Prop :=
  Nonempty (StripDiscReading I x upper disc E w)

end Reading

/-! ### Eventual windows -/

theorem norm_shiftedExp (δ : ℝ) (x : ℂ) :
    ‖shiftedExp δ x‖ = Real.exp (-Real.pi * δ) * Real.exp (-Real.pi * x.re) := by
  rw [shiftedExp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_stripExp]

/-- Eventually the root reading has no pole on bounded strip points. -/
theorem eventually_root_window {p q δ : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (ρ : ℝ) :
    ∀ᶠ m in atTop, p m * q m < 1 ∧
      ∀ x : ℂ, ‖x‖ < ρ → (q m : ℂ) * shiftedExp (δ m) x + 1 ≠ 0 := by
  set C : ℝ := Real.exp Real.pi * Real.exp (Real.pi * |ρ|) with hC
  have hCpos : 0 < C := by positivity
  have hpq : ∀ᶠ m in atTop, p m * q m < 1 := by
    have h := hp.mul hq
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  have hδ1 : ∀ᶠ m in atTop, -1 < δ m := hδ.eventually (lt_mem_nhds (by norm_num))
  have hqC : ∀ᶠ m in atTop, |q m| * C < 1 / 2 := by
    have h : Tendsto (fun m ↦ |q m| * C) atTop (𝓝 0) := by simpa using hq.abs.mul_const C
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hpq, hδ1, hqC] with m hm hδm hqm
  refine ⟨hm, fun x hx h0 ↦ ?_⟩
  have hbound : ‖shiftedExp (δ m) x‖ ≤ C := by
    rw [norm_shiftedExp, hC]
    have h1 : Real.exp (-Real.pi * δ m) ≤ Real.exp Real.pi :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have h2 : Real.exp (-Real.pi * x.re) ≤ Real.exp (Real.pi * |ρ|) := by
      apply Real.exp_le_exp.2
      have h3 : -x.re ≤ ‖x‖ := by
        have := Complex.abs_re_le_norm x
        linarith [neg_abs_le x.re]
      have h4 : ‖x‖ ≤ |ρ| := hx.le.trans (le_abs_self ρ)
      nlinarith [Real.pi_pos]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  have h1 : (q m : ℂ) * shiftedExp (δ m) x = -1 := by linear_combination h0
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_one] at h2
  have h3 : |q m| * ‖shiftedExp (δ m) x‖ ≤ |q m| * C :=
    mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  linarith

/-- Eventually bounded points of the closed upper half-plane are in the window of the disc reading. -/
theorem eventually_disc_window {ε ν : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hν : Tendsto ν atTop (𝓝 0)) (κ : ℝ) (hκ : |κ| = 1) (ρ : ℝ) :
    ∀ᶠ m in atTop, ∀ ζ : ℂ, ‖ζ‖ < ρ → ((ε m, ν m), ζ) ∈ discWindow κ := by
  set ρ' : ℝ := |ρ| + 1 with hρ'
  have hρ'pos : 0 < ρ' := by positivity
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ').exists_bound_of_continuousOn
    contDiff_expSlope.continuous.continuousOn
  have hε1 : ∀ᶠ m in atTop, |ε m| * ρ' < 1 := by
    have h : Tendsto (fun m ↦ |ε m| * ρ') atTop (𝓝 0) := by simpa using hε.abs.mul_const ρ'
    exact h.eventually (gt_mem_nhds one_pos)
  have hεle : ∀ᶠ m in atTop, |ε m| ≤ 1 := by
    have h : Tendsto (fun m ↦ |ε m|) atTop (𝓝 0) := by simpa using hε.abs
    exact h.eventually (ge_mem_nhds one_pos)
  have hν1 : ∀ᶠ m in atTop, |ν m| * (ρ' * (|C| + 1)) < 1 := by
    have h : Tendsto (fun m ↦ |ν m| * (ρ' * (|C| + 1))) atTop (𝓝 0) := by
      simpa using hν.abs.mul_const (ρ' * (|C| + 1))
    exact h.eventually (gt_mem_nhds one_pos)
  filter_upwards [hε1, hεle, hν1] with m hm1 hm2 hm3 ζ hζ
  have hζρ : ‖ζ‖ ≤ ρ' := by
    have := le_abs_self ρ
    linarith
  have hεζ : ‖(ε m : ℂ) * ζ‖ ≤ |ε m| * ρ' := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hζρ (abs_nonneg _)
  refine ⟨lt_of_le_of_lt hεζ hm1, ?_⟩
  have hin : (κ : ℂ) * ((ε m, ν m) : ℝ × ℝ).1 * ζ ∈ closedBall (0 : ℂ) ρ' := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hκ, one_mul]
    calc |ε m| * ‖ζ‖ ≤ 1 * ρ' := mul_le_mul hm2 hζρ (norm_nonneg _) zero_le_one
      _ = ρ' := one_mul _
  have hX : ‖discX κ (ε m, ν m) ζ‖ ≤ ρ' * (|C| + 1) := by
    rw [discX, norm_mul]
    exact mul_le_mul hζρ ((hC _ hin).trans (by linarith [le_abs_self C])) (norm_nonneg _)
      hρ'pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |ν m| * ‖discX κ (ε m, ν m) ζ‖ ≤ |ν m| * (ρ' * (|C| + 1)) :=
        mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    _ < 1 := hm3

/-- A rescaled point of a bounded point of the closed upper half-plane, at a small positive scale, lies
in the closed strip. -/
theorem rescaledPoint_mem_closedStrip' (upper : Bool) (σ : ℝ) {s : ℝ} (hs : 0 < s) {ζ : ℂ}
    (hζ : 0 ≤ ζ.im) (hcore : s * ‖ζ‖ ≤ 1) : rescaledPoint upper σ s ζ ∈ closedStrip := by
  have h1 : s * ζ.im ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (Complex.im_le_norm ζ) hs.le) hcore
  have h0 : 0 ≤ s * ζ.im := mul_nonneg hs.le hζ
  cases upper
  · change s * ζ.im ∈ Icc (0 : ℝ) 1
    exact ⟨h0, h1⟩
  · change 1 - s * ζ.im ∈ Icc (0 : ℝ) 1
    constructor <;> linarith

/-- A real `B` within `1/2` of `κ = ±1` has the sign of `κ`. -/
theorem sideKappa_mul_eq_abs {upper : Bool} {B : ℝ} (h : |B - sideKappa upper| < 1 / 2) :
    sideKappa upper * B = |B| ∧ 0 < |B| := by
  rw [sideKappa_eq] at h ⊢
  cases upper with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have h1 := (abs_lt.1 h).2
    have hB : B < 0 := by linarith
    rw [abs_of_neg hB]
    exact ⟨by ring, by linarith⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    have h1 := (abs_lt.1 h).1
    have hB : 0 < B := by linarith
    rw [abs_of_pos hB]
    exact ⟨by ring, hB⟩

section Main

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The limit disc of a face in the marked half-plane coordinate: the normalized chosen representative
`faceRepOut f` at the Cayley point `standardCayley ζ = (ζ - i)/(ζ + i)`. -/
def faceDiscRead {a b : O} {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    ℂ → M :=
  fun ζ ↦ discLimit f (standardCayley ζ)

/-- The limit disc in the marked half-plane coordinate is the chosen marked representative of the face
read at `mark · standardCayley ζ`. -/
theorem faceDiscRead_eq {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (ζ : ℂ) :
    faceDiscRead f ζ = (Quotient.out (faceFibre f).2.2.2.val).map.val
      (markPoint (Quotient.out (faceFibre f).2.2.2.val) * standardCayley ζ) :=
  (faceRepOut_spec f).2 _

/-- **The generic reading.** For a native geometry `D` with the face-building inputs `hI`, two distinct
labels `a ≠ b`, a stationary-bubble face `f` at the chord `z` and unary configurations `u m` from `z` to `z`
that converge natively to the published building `faceBuildingAt hI f` of `f`, on a compact manifold
with `TwoPointCharts`: the published native strips of the configurations admit a strip-level reading at
the stationary strip of `z`, the side of `f`, the limit disc `faceDiscRead f` and the energy the area of
the attached disc. -/
theorem stripDiscConverges_of_fullConverges [CompactSpace M] (hTP : TwoPointCharts I M)
    (hI : DiscFaceInputs D J μ) {a b : O} (hab : a ≠ b) {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (h : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f)) :
    StripDiscConverges I z (faceUpper f) (faceDiscRead f) ((faceRepOut f).val.map.val.area form)
      (fun m ↦ unaryConfigurationStrip D a b z z (hI.markedStripData a b) (u m)) := by
  obtain ⟨r₀, r₁, hG⟩ := faceGaugeData_of_fullConverges (I := I) hI f u h
  set upper := faceUpper f with hupper
  set κ := sideKappa upper with hκ
  set hData := hI.markedStripData a b with hDatadef
  have hflag : faceFlag f = unaryFullStripChart canonicalDomain (0, sideTime upper) := rfl
  obtain ⟨c, p, q, hp, hq, hN⟩ := root_nearIdentity hab hG hflag (sideTime_cases upper)
  obtain ⟨B, lam, ν, hB, hlam, hν, hlampos, hform⟩ :=
    disc_normalForm upper hG hflag hp hq hN
  -- The sign and the size of `B`.
  have habsκ : |κ| = 1 := abs_sideKappa upper
  have hBs : ∀ᶠ m in atTop, κ * B m = |B m| ∧ 0 < |B m| := by
    have h1 := Metric.tendsto_nhds.1 hB (1 / 2) (by norm_num)
    filter_upwards [h1] with m hm
    exact sideKappa_mul_eq_abs (by rwa [Real.dist_eq] at hm)
  have habsB : Tendsto (fun m ↦ |B m|) atTop (𝓝 1) := by
    have h1 := hB.abs
    rwa [habsκ] at h1
  -- Nodes, scales and the residual parameters.
  set σ : ℕ → ℝ := fun m ↦ c m - Real.log |B m| / Real.pi with hσ
  set ε : ℕ → ℝ := fun m ↦ lam m / |B m| with hεdef
  set s : ℕ → ℝ := fun m ↦ ε m / Real.pi with hsdef
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h1 := hlam.div habsB one_ne_zero
    rw [zero_div] at h1
    exact h1
  have hs : Tendsto s atTop (𝓝 0) := by simpa using hε.div_const Real.pi
  have hδ : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 0) := by
    have hlog : Tendsto (fun m ↦ Real.log |B m|) atTop (𝓝 0) := by
      have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp habsB
      rw [Real.log_one] at h1
      exact h1
    have h1 := (hlog.div_const Real.pi).neg
    simp only [zero_div, neg_zero] at h1
    refine h1.congr fun m ↦ ?_
    simp only [hσ]
    ring
  have hεpos : ∀ᶠ m in atTop, 0 < ε m := by
    filter_upwards [hlampos, hBs] with m h1 h2
    exact div_pos h1 h2.2
  have hspos : ∀ᶠ m in atTop, 0 < s m := hεpos.mono fun m hm ↦ div_pos hm Real.pi_pos
  set scale : ℕ → ℝ := fun m ↦ if 0 < s m then s m else 1 with hscale
  have hscale_eq : ∀ᶠ m in atTop, scale m = s m := hspos.mono fun m hm ↦ by
    simp only [hscale, hm, ↓reduceIte]
  -- The root reading.
  have hroot_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (rootLimit hI z) (closedDisc ∩ rootOpen (faceFlag f)) :=
    (stationaryFill D hI.markedStripData hI.closed z canonicalDomain).solution.smooth.mono
      fun w hw ↦ ⟨hw.1, hw.2.1⟩
  have hGs0 : ∀ K : Set ℂ, IsCompact K → K ⊆ closedDisc ∩ rootOpen (faceFlag f) →
      ∀ᶠ m in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (gauged u r₀ m) K :=
    fun K hK hKS ↦ gauged_contMDiffOn r₀ (hG.rootLanding K hK hKS)
  have hC00 := tendstoUniformlyOn_of_jets hTP hroot_smooth.continuousOn hG.rootJets
  have hq0 : Tendsto (fun m ↦ ((p m, q m), σ m - c m)) atTop
      (𝓝 ((((0 : ℝ), (0 : ℝ)), (0 : ℝ)) : (ℝ × ℝ) × ℝ)) :=
    (hp.prodMk_nhds hq).prodMk_nhds hδ
  have hid0 : ∀ ρ : ℝ, ∀ᶠ m in atTop, ∀ x ∈ complexStrip, ‖x‖ < ρ →
      (fun m x ↦ (unaryConfigurationStrip D a b z z hData (u m)).val.complexMap
        (x + (σ m : ℂ))) m x =
      gauged u r₀ m ((fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ rootRead canonicalDomain pz.1 pz.2)
        (((p m, q m), σ m - c m), x)) := by
    intro ρ
    filter_upwards [hN, eventually_root_window hp hq hδ ρ] with m hNm hwin x hx hxρ
    have h1 := root_read_eq (z := z) (u := u) (r₀ := r₀) hData hNm hx (hwin.2 x hxρ) hwin.1
    rw [show c m + (σ m - c m) = σ m by ring] at h1
    exact h1
  have htgt0 : ∀ x ∈ complexStrip, ((((0 : ℝ), (0 : ℝ)), (0 : ℝ)), x) ∈ rootWindow →
      (chordStationaryStrip (D.pairData a b) z).complexMap x =
        rootLimit hI z ((fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ rootRead canonicalDomain pz.1 pz.2)
          ((((0 : ℝ), (0 : ℝ)), (0 : ℝ)), x)) := by
    intro x hx _
    change _ = rootLimit hI z (rootRead canonicalDomain ((0, 0), 0) x)
    rw [rootRead_zero canonicalDomain hx, rootLimit, stationaryFill_apply,
      unaryTime_fullStripChart _ (show (x.re, x.im) ∈ closedStrip from hx)]
    rfl
  have hKU0 : ∀ x ∈ complexStrip \ ((({sideNode upper} : Finset ℂ)) : Set ℂ),
      (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ rootRead canonicalDomain pz.1 pz.2)
        ((((0 : ℝ), (0 : ℝ)), (0 : ℝ)), x) ∈ rootOpen (faceFlag f) := by
    intro x hx
    have hxs : (x.re, x.im) ∈ closedStrip := show x.im ∈ Icc (0 : ℝ) 1 from hx.1
    have hxn : (x.re, x.im) ≠ ((0 : ℝ), sideTime upper) := fun h' ↦
      hx.2 (by rw [Finset.coe_singleton]; exact eq_sideNode_of h')
    change rootRead canonicalDomain ((0, 0), 0) x ∈ rootOpen (faceFlag f)
    rw [rootRead_zero canonicalDomain hx.1]
    exact (chart_mem_rootLocus hflag (sideTime_cases upper) hxs hxn).2
  -- The disc reading.
  have hdisc_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (discLimit f) (closedDisc ∩ {1}ᶜ) :=
    (faceRepOut f).val.map.val.smooth.mono inter_subset_left
  have hGs1 : ∀ K : Set ℂ, IsCompact K → K ⊆ closedDisc ∩ {1}ᶜ →
      ∀ᶠ m in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (gauged u r₁ m) K :=
    fun K hK hKS ↦ gauged_contMDiffOn r₁ (hG.discLanding K hK hKS)
  have hC01 := tendstoUniformlyOn_of_jets hTP hdisc_smooth.continuousOn hG.discJets
  have hq1 : Tendsto (fun m ↦ (ε m, ν m)) atTop (𝓝 (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ)) :=
    hε.prodMk_nhds hν
  have hid1 : ∀ ρ : ℝ, ∀ᶠ m in atTop, ∀ ζ ∈ boundaryHalfPlane, ‖ζ‖ < ρ →
      (fun m ζ ↦ stripMap (unaryConfigurationStrip D a b z z hData (u m)).val.map
        (rescaledPoint upper (σ m) (scale m) ζ)) m ζ =
      gauged u r₁ m ((fun pz : (ℝ × ℝ) × ℂ ↦ discRead κ pz.1 pz.2) ((ε m, ν m), ζ)) := by
    intro ρ
    have hcore : ∀ᶠ m in atTop, s m * (|ρ| + 1) ≤ 1 / 8 := by
      have h1 : Tendsto (fun m ↦ s m * (|ρ| + 1)) atTop (𝓝 0) := by simpa using hs.mul_const _
      exact h1.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [hform, hBs, hscale_eq, hspos, eventually_disc_window hε hν κ habsκ ρ,
      hcore] with m hfm hBm hsc hspm hwin hcm ζ hζ hζρ
    have hnorm : s m * ‖ζ‖ ≤ 1 := by
      have h1 : ‖ζ‖ ≤ |ρ| + 1 := by linarith [le_abs_self ρ]
      nlinarith
    have hstrip : rescaledPoint upper (σ m) (s m) ζ ∈ closedStrip :=
      rescaledPoint_mem_closedStrip' upper (σ m) hspm (show 0 ≤ ζ.im from hζ) hnorm
    change stripMap _ (rescaledPoint upper (σ m) (scale m) ζ) = _
    rw [hsc]
    exact disc_read_eq hData hfm hBm.1 hBm.2 hζ (hwin ζ hζρ) hstrip
  have htgt1 : ∀ ζ ∈ boundaryHalfPlane, ((((0 : ℝ), (0 : ℝ)) : ℝ × ℝ), ζ) ∈ discWindow κ →
      faceDiscRead f ζ = discLimit f ((fun pz : (ℝ × ℝ) × ℂ ↦ discRead κ pz.1 pz.2)
        ((((0 : ℝ), (0 : ℝ)) : ℝ × ℝ), ζ)) := by
    intro ζ _ _
    change discLimit f (standardCayley ζ) = discLimit f (discRead κ (0, 0) ζ)
    rw [discRead_zero]
    rfl
  have hUHP : UniqueDiffOn ℝ boundaryHalfPlane := TauCeti.uniqueDiffOn_setOfPred_le_im 0
  refine ⟨⟨σ, scale, fun m ↦ ?_, ?_, ⟨fun K hK hKS ↦ ?_, fun K hK hKS y hy k ↦ ?_⟩,
    ⟨fun K hK hKS ↦ ?_, fun K hK hKS y hy k ↦ ?_⟩, ?_⟩⟩
  · simp only [hscale]
    split_ifs with h0
    · exact h0
    · exact one_pos
  · exact hs.congr' (hscale_eq.mono fun m hm ↦ hm.symm)
  · exact tendstoUniformlyOn_moving_read hTP (gauged u r₀) (rootLimit hI z) isClosed_closedBall
      DiscAutomorphism.uniqueDiffOn_closedDisc (isOpen_rootOpen _) hroot_smooth hGs0 hC00
      hG.rootJets _ isOpen_rootWindow uniqueDiffOn_complexStrip (contDiffOn_rootRead _)
      (rootRead_mem_closedDisc _) hq0 _ _ hid0 htgt0 hK (fun x hx ↦ (hKS hx).1)
      (fun x _ ↦ mem_rootWindow_zero x) (fun x hx ↦ hKU0 x (hKS hx))
  · exact tendstoUniformlyOn_jets_moving_read (gauged u r₀) (rootLimit hI z) isClosed_closedBall
      DiscAutomorphism.uniqueDiffOn_closedDisc (isOpen_rootOpen _) hroot_smooth hGs0 hC00
      hG.rootJets _ isOpen_rootWindow uniqueDiffOn_complexStrip (contDiffOn_rootRead _)
      (rootRead_mem_closedDisc _) hq0 _ _ hid0 htgt0 hK (fun x hx ↦ (hKS hx).1)
      (fun x _ ↦ mem_rootWindow_zero x) (fun x hx ↦ hKU0 x (hKS hx)) y hy k
  · exact tendstoUniformlyOn_moving_read hTP (gauged u r₁) (discLimit f) isClosed_closedBall
      DiscAutomorphism.uniqueDiffOn_closedDisc isOpen_compl_singleton hdisc_smooth hGs1 hC01
      hG.discJets _ (isOpen_discWindow κ) hUHP (contDiffOn_discRead habsκ)
      (discRead_mem_closedDisc habsκ) hq1 _ _ hid1 htgt1 hK hKS
      (fun ζ _ ↦ mem_discWindow_zero κ ζ) (fun ζ hζ ↦ discRead_zero_ne_one κ (hKS hζ))
  · exact tendstoUniformlyOn_jets_moving_read (gauged u r₁) (discLimit f) isClosed_closedBall
      DiscAutomorphism.uniqueDiffOn_closedDisc isOpen_compl_singleton hdisc_smooth hGs1 hC01
      hG.discJets _ (isOpen_discWindow κ) hUHP (contDiffOn_discRead habsκ)
      (discRead_mem_closedDisc habsκ) hq1 _ _ hid1 htgt1 hK hKS
      (fun ζ _ ↦ mem_discWindow_zero κ ζ) (fun ζ hζ ↦ discRead_zero_ne_one κ (hKS hζ)) y hy k
  · refine hG.energy.congr fun m ↦ ?_
    exact ((unaryConfigurationStrip_readback D a b z z hData (u m)).2.1).symm

/-- **The retained reading** of native convergence to a disc face: the chosen nodes and scales with all
the clauses of `StripDiscReading`, for the published native strips of the configurations. -/
def nativeDiscReading [CompactSpace M] (hTP : TwoPointCharts I M)
    (hI : DiscFaceInputs D J μ) {a b : O} (hab : a ≠ b) {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (h : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f)) :
    StripDiscReading I z (faceUpper f) (faceDiscRead f) ((faceRepOut f).val.map.val.area form)
      (fun m ↦ unaryConfigurationStrip D a b z z (hI.markedStripData a b) (u m)) :=
  Classical.choice (stripDiscConverges_of_fullConverges hTP hI hab f u h)

end Main

end JainFirst.Unconditional.DiscNativeConvergence
