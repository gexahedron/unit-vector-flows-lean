module

public import JainFirst.Unconditional.Extraction.StripChainConvergence
public import JainFirst.NativeInterface.V2.UnaryConfigurationStripConversion
public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Unconditional.Extraction.PositiveFaceBuildings

/-!
# Gate 3, package G3-F1: stability of unary components

`unaryComponentStable_of_markedStripData` proves the G3-F1 input
`UnaryComponentStable D J` (every unary configuration, as a main component with no node mark,
has finitely many actual automorphisms and a nonconstant map) for every geometry whose unary
marked data are the explicit strip data of its pairs (`UnaryMarkedStripData D`, a named fact of
the block and block-seed families, preserved by pullback: `unaryMarkedStripData_pullback`).

Proof: an automorphism fixes both punctures and preserves the punctured disc, so in the upper
half-plane coordinate of the domain it fixes `0` and `∞` and preserves the closed upper half
plane: it is a positive scaling, i.e. the strip translation `levelGauge d d a`
(`exists_shift_of_fixes`). Invariance of the map under a nonzero translation makes the native
strip of the configuration independent of the length coordinate (iterate and pass to the ends),
contradicting nonstationarity. Hence the automorphism group is trivial.
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Möbius maps fixing both punctures and the punctured disc -/

theorem upperGL_im_nonneg (d : PolygonDomain 1) {w : ℂ}
    (h : upperGL d • (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface) :
    0 ≤ w.im := by
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨q, hq, rfl⟩ := (unaryFullStripChart_bijOn d).surjOn hz
  have he' : upperGL d • (stripExp q.1 q.2 : OnePoint ℂ) = upperGL d • (w : OnePoint ℂ) :=
    (upperGL_smul_stripExp d hq).trans he
  rw [smul_left_cancel_iff] at he'
  rw [← OnePoint.coe_injective he']
  exact stripExp_im_nonneg hq

theorem stripExp_eq (s t : ℝ) :
    stripExp s t = -Complex.exp (-(Real.pi : ℂ) * ((s : ℂ) + (t : ℂ) * Complex.I)) := by
  rfl

theorem stripExp_zero_zero : stripExp 0 0 = -1 := by
  rw [stripExp_eq]
  simp

theorem stripExp_zero_one : stripExp 0 1 = 1 := by
  have h : -(Real.pi : ℂ) * (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
      -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [stripExp_eq, h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem stripExp_zero_half : stripExp 0 (1 / 2) = Complex.I := by
  have h : -(Real.pi : ℂ) * (((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [stripExp_eq, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- A Möbius map fixing both punctures of a unary domain and preserving its punctured disc is
a strip translation. -/
theorem exists_shift_of_fixes (d : PolygonDomain 1) (g : GL (Fin 2) ℂ)
    (h0 : g • ((d.puncture 0 : ℂ) : OnePoint ℂ) = (d.puncture 0 : OnePoint ℂ))
    (h1 : g • ((d.puncture 1 : ℂ) : OnePoint ℂ) = (d.puncture 1 : OnePoint ℂ))
    (hsurf : ∀ z ∈ d.surface,
      g • (z : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface) :
    ∃ a : ℝ, ∀ w : OnePoint ℂ, g • w = levelGL d d a • w := by
  set U := upperGL d
  obtain ⟨h, hh⟩ : ∃ h, h = U⁻¹ * g * U := ⟨_, rfl⟩
  have hgU : g * U = U * h := by rw [hh]; group
  have hg : g = U * h * U⁻¹ := by rw [hh]; group
  have hinf : h • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [hh, mul_smul, mul_smul, upperGL_smul_infty, h0, ← upperGL_smul_infty d, inv_smul_smul]
  have hzero : h • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hh, mul_smul, mul_smul, upperGL_smul_zero, h1, ← upperGL_smul_zero d, inv_smul_smul]
  have h10 : h 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 hinf
  have hdet : h 0 0 * h 1 1 ≠ 0 := by
    have hd := h.det_ne_zero
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
  have h11 : h 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have hden (w : ℂ) : h 1 0 * w + h 1 1 ≠ 0 := by rw [h10, zero_mul, zero_add]; exact h11
  have h01 : h 0 1 = 0 := by
    have hz := hzero
    rw [gl_smul_coe (hden 0)] at hz
    have hz' := OnePoint.coe_injective hz
    rw [mul_zero, zero_add, h10, zero_mul, zero_add] at hz'
    exact (div_eq_zero_iff.1 hz').resolve_right h11
  set lam := h 0 0 / h 1 1 with hlam
  have hmul (w : ℂ) : h • (w : OnePoint ℂ) = ((lam * w : ℂ) : OnePoint ℂ) := by
    rw [gl_smul_coe (hden w), h01, h10, add_zero, zero_mul, zero_add, hlam]
    congr 1
    field_simp
  have him (p : ℝ × ℝ) (hp : p ∈ closedStrip) : 0 ≤ (lam * stripExp p.1 p.2).im := by
    apply upperGL_im_nonneg d
    rw [← hmul, ← mul_smul, ← hgU, mul_smul, upperGL_smul_stripExp d hp]
    exact hsurf _ ((unaryFullStripChart_bijOn d).mapsTo hp)
  have hA := him (0, 0) ⟨le_rfl, zero_le_one⟩
  have hB := him (0, 1) ⟨zero_le_one, le_rfl⟩
  have hC := him (0, 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [stripExp_zero_zero, stripExp_zero_one, stripExp_zero_half, mul_neg, mul_one,
    Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    add_zero] at hA hB hC
  have hlim : lam.im = 0 := le_antisymm (by linarith) hB
  have hlam0 : lam ≠ 0 := div_ne_zero (left_ne_zero_of_mul hdet) h11
  have hlre : 0 < lam.re := by
    rcases hC.lt_or_eq with h' | h'
    · exact h'
    · exact absurd (Complex.ext h'.symm hlim) hlam0
  refine ⟨-Real.log lam.re / Real.pi, fun w ↦ ?_⟩
  have hexp : Real.exp (-Real.pi * (-Real.log lam.re / Real.pi)) = lam.re := by
    rw [show -Real.pi * (-Real.log lam.re / Real.pi) = Real.log lam.re by
      field_simp [Real.pi_ne_zero]]
    exact Real.exp_log hlre
  have hshift : ∀ w : OnePoint ℂ,
      h • w = shiftGL (-Real.log lam.re / Real.pi) • w := by
    intro w
    induction w using OnePoint.rec with
    | infty => rw [hinf, shiftGL_smul_infty]
    | coe z =>
      rw [hmul, shiftGL_smul_coe, hexp]
      congr 2
      exact Complex.ext rfl (by simpa using hlim)
  rw [hg, levelGL, mul_smul, mul_smul, mul_smul, mul_smul, hshift]

theorem levelGL_zero (d : PolygonDomain 1) (w : OnePoint ℂ) : levelGL d d 0 • w = w := by
  have h1 : shiftGL 0 = 1 := by
    apply Units.ext
    change !![(Real.exp (-Real.pi * 0) : ℂ), 0; 0, 1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [levelGL, h1, mul_one, mul_inv_cancel, one_smul]

/-! ### Stability of unary components -/

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- Named fact of the block and block-seed families (all label pairs): the unary marked data
are the explicit strip data of the pair, with the explicit expansion. -/
def UnaryMarkedStripData : Prop :=
  ∀ (a b : O) (d : PolygonDomain 1), unaryMarkedData D ![a, b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩

variable {D J}

theorem unaryStripData_of_marked (h : UnaryMarkedStripData D) (a b : O) :
    UnaryStripData D a b := fun d ↦ by
  have := congrArg Sigma.fst (h a b d)
  exact this

/-- Pullbacks of geometries keep the named fact. -/
theorem unaryMarkedStripData_pullback {O' : Type} (h : UnaryMarkedStripData D) (f : O' → O) :
    UnaryMarkedStripData (Floer.V2.pullbackGeometry D f) := by
  intro a b d
  rw [pullbackGeometry_unaryMarkedData]
  have hX : (f ∘ (![a, b] : Fin 2 → O')) = ![f a, f b] := by
    funext i
    fin_cases i <;> rfl
  rw [hX, h (f a) (f b) d]
  rfl

/-- A unary native strip invariant under a nonzero length translation is stationary. -/
theorem not_nonstationary_of_translation_invariant {A : StripData form} {L₀ L₁ : Set M}
    {x y : HamiltonianChord A L₀ L₁} (v : Strip A x y) {a : ℝ} (ha : a ≠ 0)
    (hinv : ∀ p ∈ closedStrip, stripMap v.map p = stripMap v.map (p.1 + a, p.2)) :
    ¬ v.Nonstationary := by
  rintro ⟨s, s', t, hne⟩
  have hct : chordParameter (t : ℝ) = t := Set.projIcc_val zero_le_one t
  have hper : ∀ (s : ℝ) (n : ℕ),
      v.map (stripParameter (s + n * a), t) = v.map (stripParameter s, t) := by
    intro s n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : ((s + n * a : ℝ), (t : ℝ)) ∈ closedStrip := t.2
      have := hinv _ hp
      simp only [stripMap, hct] at this
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← this, ih]
  have hlimit : ∀ e : ChordInterval,
      Tendsto (fun n : ℕ ↦ stripParameter (s + n * a)) atTop (𝓝 e) →
      Tendsto (fun n : ℕ ↦ stripParameter (s' + n * a)) atTop (𝓝 e) → False := by
    intro e he he'
    have hc := v.map.continuous
    have h1 := ((hc.tendsto _).comp (he.prodMk_nhds tendsto_const_nhds)).congr
      (fun n ↦ hper s n)
    have h2 := ((hc.tendsto _).comp (he'.prodMk_nhds tendsto_const_nhds)).congr
      (fun n ↦ hper s' n)
    exact hne ((tendsto_nhds_unique tendsto_const_nhds h1).trans
      (tendsto_nhds_unique tendsto_const_nhds h2).symm)
  rcases ha.lt_or_gt with hneg | hpos
  · have hs (r : ℝ) : Tendsto (fun n : ℕ ↦ r + n * a) atTop atBot :=
      tendsto_atBot_add_const_left _ r
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg)
    exact hlimit chordStart (stripParameter_tendsto_atBot.comp (hs s))
      (stripParameter_tendsto_atBot.comp (hs s'))
  · have hs (r : ℝ) : Tendsto (fun n : ℕ ↦ r + n * a) atTop atTop :=
      tendsto_atTop_add_const_left _ r (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    exact hlimit chordFinish (stripParameter_tendsto_atTop.comp (hs s))
      (stripParameter_tendsto_atTop.comp (hs s'))

/-- **G3-F1 for one unary configuration.** -/
theorem unaryComponent_stable (h : UnaryMarkedStripData D) {a b : O}
    {input output : D.Generators a b}
    (u : D.Configurations ![a, b] (unaryInputs D a b input) output) :
    let c : BuildingComponent D J := .main 1 ![a, b] (unaryInputs D a b input) output u.val.1 u.val.2
    Finite (ComponentAutomorphisms (c.source D J) (c.map D J) (c.side D J) (c.endPoint D J)
      [] (c.oneForm D J) (c.structure D J)) ∧
    ¬ ∃ y, ∀ w ∈ c.source D J, c.map D J w = y := by
  intro c
  obtain ⟨v, -, -, -, hv⟩ := exists_unaryConfiguration_strip_of_actualMarkedData D a b (h a b) u
  set d := u.val.1
  set f := u.val.2.solution.toFun
  have hstat : ∀ a' : ℝ, a' ≠ 0 →
      (∀ p ∈ closedStrip, f (unaryFullStripChart d p) =
        f (unaryFullStripChart d (p.1 + a', p.2))) → False := by
    intro a' ha' hinv
    refine not_nonstationary_of_translation_invariant v.val ha' (fun p hp ↦ ?_) v.property
    rw [hv hp, hv (show (p.1 + a', p.2) ∈ closedStrip from hp)]
    exact hinv p hp
  have hsource : c.source D J = (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface := rfl
  refine ⟨?_, ?_⟩
  · apply Set.Finite.to_subtype
    refine (Set.finite_singleton (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞)).subset ?_
    intro r hr
    obtain ⟨hsrc, hmap, -, hend, -, -⟩ := hr
    obtain ⟨g, hg⟩ := r.exists_coe_eq_smul (by simp)
    have h0 : g • ((d.puncture 0 : ℂ) : OnePoint ℂ) = (d.puncture 0 : OnePoint ℂ) := by
      have := hend 0 _ rfl
      rw [hg] at this
      exact this
    have h1 : g • ((d.puncture 1 : ℂ) : OnePoint ℂ) = (d.puncture 1 : OnePoint ℂ) := by
      have := hend 1 _ rfl
      rw [hg] at this
      exact this
    have hsurf : ∀ z ∈ d.surface,
        g • (z : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface := by
      intro z hz
      have hm : r (z : OnePoint ℂ) ∈ c.source D J := by
        rw [← hsrc]
        exact mem_image_of_mem _ (by rw [hsource]; exact ⟨z, hz, rfl⟩)
      rw [hg, hsource] at hm
      exact hm
    obtain ⟨a', ha'⟩ := exists_shift_of_fixes d g h0 h1 hsurf
    have hinv : ∀ p ∈ closedStrip, f (unaryFullStripChart d p) =
        f (unaryFullStripChart d (p.1 + a', p.2)) := by
      intro p hp
      have hm := hmap (show ((unaryFullStripChart d p : ℂ) : OnePoint ℂ) ∈ c.source D J by
        rw [hsource]
        exact ⟨_, (unaryFullStripChart_bijOn d).mapsTo hp, rfl⟩)
      have hr : r ((unaryFullStripChart d p : ℂ) : OnePoint ℂ) =
          ((unaryFullStripChart d (p.1 + a', p.2) : ℂ) : OnePoint ℂ) := by
        rw [hg]
        change g • _ = _
        rw [ha', ← levelGauge_apply]
        exact levelGauge_chart d d a' hp
      have hm' : c.map D J ((unaryFullStripChart d p : ℂ) : OnePoint ℂ) =
          c.map D J (r ((unaryFullStripChart d p : ℂ) : OnePoint ℂ)) := hm
      rw [hr] at hm'
      exact hm'
    by_cases ha0 : a' = 0
    · subst ha0
      refine Diffeomorph.ext fun w ↦ ?_
      rw [hg]
      change g • w = w
      rw [ha', levelGL_zero]
    · exact (hstat a' ha0 hinv).elim
  · rintro ⟨y, hy⟩
    refine hstat 1 one_ne_zero fun p hp ↦ ?_
    have hp' : (p.1 + 1, p.2) ∈ closedStrip := hp
    exact (hy _ ⟨_, (unaryFullStripChart_bijOn d).mapsTo hp, rfl⟩).trans
      (hy _ ⟨_, (unaryFullStripChart_bijOn d).mapsTo hp', rfl⟩).symm

/-- **G3-F1.** Geometries whose unary marked data are the explicit strip data satisfy
`UnaryComponentStable`. -/
theorem unaryComponentStable_of_markedStripData (h : UnaryMarkedStripData D) :
    UnaryComponentStable D J := by
  unfold UnaryComponentStable
  intro X x z u
  obtain ⟨a, b, rfl⟩ : ∃ a b, X = ![a, b] := ⟨X 0, X 1, by funext i; fin_cases i <;> rfl⟩
  have hx : x = unaryInputs D a b (x 0) := by
    funext i
    fin_cases i
    rfl
  revert u
  rw [hx]
  intro u
  exact unaryComponent_stable h u

end JainFirst.Unconditional.Extraction
