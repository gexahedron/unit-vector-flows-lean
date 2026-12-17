module

public import JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.PerturbationConditions

/-!
# The perturbation conditions are conditions on the chosen data

`FloerGeometry.ZeroBoundaryPerturbation` and `FloerGeometry.MatchesEnds` constrain the
Hamiltonian one-forms chosen in a `FloerGeometry`. Neither holds for every datum: shifting
the two coefficients of every polygon perturbation by constants gives another datum with the
same pair data, end charts and expansions, and the shift changes both conditions at a point
where the relevant tangent vector is nonzero. Hence each condition fails for some datum as
soon as there is any datum at all, and both are requirements on the eventual construction.

We also record that the datum with vanishing polygon perturbations satisfies
`ZeroBoundaryPerturbation`.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

namespace PolygonData

variable {n : ℕ} {d : PolygonDomain n}

/-- Replace the two perturbation coefficients by the given smooth families, keeping the
complex structures and end charts. -/
def withHamiltonian (P : PolygonData d form) (hR hI : ℂ → M → ℝ)
    (sR : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ hR p.1 p.2) (d.surface ×ˢ univ))
    (sI : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ hI p.1 p.2) (d.surface ×ˢ univ)) :
    PolygonData d form where
  hamiltonianReal := hR
  hamiltonianImag := hI
  smoothReal := sR
  smoothImag := sI
  complexStructure := P.complexStructure
  smoothStructure := P.smoothStructure
  compatible := P.compatible
  endChart := P.endChart
  separatedEnds := P.separatedEnds

/-- Shift the two perturbation coefficients by constants. -/
def shift (P : PolygonData d form) (a b : ℝ) : PolygonData d form :=
  P.withHamiltonian (fun z x ↦ P.hamiltonianReal z x + a) (fun z x ↦ P.hamiltonianImag z x + b)
    (P.smoothReal.add contMDiffOn_const) (P.smoothImag.add contMDiffOn_const)

/-- The polygon datum with vanishing perturbation one-form. -/
def zeroHamiltonian (P : PolygonData d form) : PolygonData d form :=
  P.withHamiltonian (fun _ _ ↦ 0) (fun _ _ ↦ 0) contMDiffOn_const contMDiffOn_const

end PolygonData

/-- An expansion only depends on the end charts, which are unchanged by a new
perturbation one-form. -/
def PolygonExpansion.withHamiltonian {n : ℕ} {d : PolygonDomain n} {P : PolygonData d form}
    (Q : PolygonExpansion P) (hR hI : ℂ → M → ℝ)
    (sR : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ hR p.1 p.2) (d.surface ×ˢ univ))
    (sI : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ hI p.1 p.2) (d.surface ×ˢ univ)) :
    PolygonExpansion (P.withHamiltonian hR hI sR sI) where
  beginAngle := Q.beginAngle
  endAngle := Q.endAngle
  angleRange := Q.angleRange
  ordered := Q.ordered
  embed := Q.embed
  isEmbedding := Q.isEmbedding
  range_embed := Q.range_embed
  side_embed := Q.side_embed
  endLimit := Q.endLimit

namespace FloerGeometry

variable {L : O → Set M}

/-- Shift every polygon perturbation by the constant one-form `a dx + b dy`, keeping the pair
data, the end charts and the expansions. -/
def shift (D : FloerGeometry (form := form) L) (a b : ℝ) : FloerGeometry (form := form) L where
  pairData := D.pairData
  polygonData n X d := (D.polygonData n X d).shift a b
  expand n X d := (D.expand n X d).withHamiltonian _ _ _ _
  degree := D.degree

/-- Replace every polygon perturbation by zero, keeping the pair data and the end charts. -/
def zeroPolygonHamiltonian (D : FloerGeometry (form := form) L) :
    FloerGeometry (form := form) L where
  pairData := D.pairData
  polygonData n X d := (D.polygonData n X d).zeroHamiltonian
  expand n X d := (D.expand n X d).withHamiltonian _ _ _ _
  degree := D.degree

/-- Vanishing polygon perturbations satisfy the boundary condition. -/
theorem zeroPolygonHamiltonian_zeroBoundaryPerturbation (D : FloerGeometry (form := form) L) :
    D.zeroPolygonHamiltonian.ZeroBoundaryPerturbation := by
  unfold ZeroBoundaryPerturbation
  intro n X d i z _ x
  change _ * 0 + _ * 0 = 0
  ring

/-- The one-puncture domain with its puncture at `-1`. -/
def halfTurnDomain : PolygonDomain 0 where
  angle _ := Real.pi
  angle_nonneg _ := Real.pi_pos.le
  angle_lt _ := by linarith [Real.pi_pos]
  ordered i j h := absurd h (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; exact lt_irrefl _)

theorem I_mem_halfTurnDomain_side : Complex.I ∈ halfTurnDomain.side 0 := by
  refine ⟨Real.pi / 2, ?_, ?_⟩
  · simp only [halfTurnDomain, Fin.val_zero, ite_true, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I

/-- Shifting the perturbations by a nonzero real constant destroys the boundary condition. -/
theorem not_zeroBoundaryPerturbation_shift [Nonempty M] [Nonempty O]
    (D : FloerGeometry (form := form) L) (h : D.ZeroBoundaryPerturbation) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : ¬ (D.shift a b).ZeroBoundaryPerturbation := by
  unfold ZeroBoundaryPerturbation at h ⊢
  intro h'
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨o⟩ := ‹Nonempty O›
  have h₀ := h 0 (fun _ ↦ o) halfTurnDomain 0 Complex.I I_mem_halfTurnDomain_side x
  have h₁ := h' 0 (fun _ ↦ o) halfTurnDomain 0 Complex.I I_mem_halfTurnDomain_side x
  simp only [shift, PolygonData.shift, PolygonData.withHamiltonian, Complex.I_mul_I,
    Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at h₀ h₁
  apply ha
  linarith

/-- `ZeroBoundaryPerturbation` is not a theorem about all data: whenever a datum exists, some
datum violates it. -/
theorem exists_not_zeroBoundaryPerturbation [Nonempty M] [Nonempty O]
    (D : FloerGeometry (form := form) L) :
    ∃ D' : FloerGeometry (form := form) L, ¬ D'.ZeroBoundaryPerturbation := by
  by_cases h : D.ZeroBoundaryPerturbation
  · exact ⟨D.shift 1 0, D.not_zeroBoundaryPerturbation_shift h one_ne_zero 0⟩
  · exact ⟨D, h⟩

theorem convex_endHalfStrip (out : Bool) : Convex ℝ (endHalfStrip out) := by
  cases out
  · exact (convex_Ici (0 : ℝ)).prod (convex_Icc (0 : ℝ) 1)
  · exact (convex_Iic (0 : ℝ)).prod (convex_Icc (0 : ℝ) 1)

/-- An injective differentiable chart on a half-strip has some nonzero derivative. -/
theorem exists_fderivWithin_ne_zero {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}
    (e : StripLikeEnd d i) :
    ∃ z ∈ endHalfStrip (decide (i = 0)), ∃ v : ℝ × ℝ,
      fderivWithin ℝ e.toFun (endHalfStrip (decide (i = 0))) z v ≠ 0 := by
  set U := endHalfStrip (decide (i = 0))
  have hdiff : DifferentiableOn ℝ e.toFun U :=
    e.smooth.differentiableOn (by simp)
  by_contra hne
  push Not at hne
  have hzero : ∀ z ∈ U, fderivWithin ℝ e.toFun U z = 0 := fun z hz ↦
    ContinuousLinearMap.ext fun v ↦ hne z hz v
  have hp : ((if decide (i = 0) then (-1 : ℝ) else 1), (0 : ℝ)) ∈ U := by
    by_cases hi : i = 0 <;> simp [U, endHalfStrip, hi]
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ U := by
    by_cases hi : i = 0 <;> simp [U, endHalfStrip, hi]
  have heq := (convex_endHalfStrip _).is_const_of_fderivWithin_eq_zero hdiff hzero hp hq
  have := e.inj hp hq heq
  by_cases hi : i = 0 <;> simp [hi] at this

/-- Shifting by the components of a nonzero end-chart derivative destroys the matching
condition at the ends. -/
theorem not_matchesEnds_shift (D : FloerGeometry (form := form) L) (h : D.MatchesEnds)
    {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n) (i : Fin (n + 1)) (x : M)
    {z : ℝ × ℝ} (hz : z ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ)
    (hw : fderivWithin ℝ ((D.polygonData n X d).endChart i).toFun
      (endHalfStrip (decide (i = 0))) z v ≠ 0) :
    let w := fderivWithin ℝ ((D.polygonData n X d).endChart i).toFun
      (endHalfStrip (decide (i = 0))) z v
    ¬ (D.shift w.re w.im).MatchesEnds := by
  unfold MatchesEnds at h
  intro w h'
  unfold MatchesEnds at h'
  have h₀ := (h n X d i z hz x).1 v
  have h₁ := (h' n X d i z hz x).1 v
  simp only [shift, PolygonData.shift, PolygonData.withHamiltonian, stripDataAtEnd] at h₀ h₁
  have hsq : w.re * w.re + w.im * w.im = 0 := by
    change w.re * _ + w.im * _ = _ at h₀
    change w.re * (_ + w.re) + w.im * (_ + w.im) = _ at h₁
    linarith
  apply hw
  apply Complex.ext
  · change w.re = 0
    nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
  · change w.im = 0
    nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]

/-- `MatchesEnds` is not a theorem about all data: whenever a datum exists, some datum
violates it. -/
theorem exists_not_matchesEnds [Nonempty M] [Nonempty O]
    (D : FloerGeometry (form := form) L) :
    ∃ D' : FloerGeometry (form := form) L, ¬ D'.MatchesEnds := by
  by_cases h : D.MatchesEnds
  · obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨o⟩ := ‹Nonempty O›
    obtain ⟨z, hz, v, hv⟩ :=
      exists_fderivWithin_ne_zero ((D.polygonData 0 (fun _ ↦ o) halfTurnDomain).endChart 0)
    exact ⟨_, D.not_matchesEnds_shift h (fun _ ↦ o) halfTurnDomain 0 x hz v hv⟩
  · exact ⟨D, h⟩

end FloerGeometry

end JainFirst.Floer
