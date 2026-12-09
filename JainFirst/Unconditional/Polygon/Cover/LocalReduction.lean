module

public import JainFirst.Unconditional.Polygon.Cover.UniversalTopology
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-!
# Local universal coverage from centre parity charts and tube recovery

The named input `SelectedLocalCoverage G φ` (`Cover/UniversalTopology.lean`) is split into two named
inputs about the selected universal charts:

* `SelectedExactParityCharts G φ` (centre parity, package C3): at every normalized universal solution
  `s₀` some chart is centred at `s₀` (`ChartCentredAt`), has EXACT zeros (`ChartExactZeros`: every
  point of the region whose transported tube map is a native polygon of `D⋆ param` is a zero of the
  section at `param`), and has the centre parity.
* `SelectedTubeRecovery G φ` (the analytic core): for every chart centred at `s₀`, every solution of
  the same profile near `s₀` (seed, angles, filled map) has a tube coordinate `ξ` over the reference
  domain, as small as wanted in `W^{1,4}_{δ⋆}`, whose transported tube map is the solution.

`selectedLocalCoverage_of_exact`: both inputs give `SelectedLocalCoverage G φ` (domain parameter
recovery, chord bookkeeping, openness of the universal neighbourhood, exact zeros).

Why exact zeros: the structure `SelectedUniversalChart` only records zeros ⇒ polygons. The literal
statement "every chart centred at a solution has the centre parity" is false: replacing the section
`N` by `ι ∘ (N, f)` with `ι : L⁴ × ℝ ≃L L⁴` and a linear `f` nonzero on the kernel keeps every field
of the structure (fewer zeros, still polygons; joint surjectivity; Fredholm of constant index on a
smaller `U`) and changes the fixed index by `-1`. With exact zeros this modification is excluded.
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Cover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

/-- The normalized source parameter of a normalized domain. -/
@[expose] def domainParameter {n : ℕ} (hn : 2 ≤ n) (d : NormalizedDomain n) : Fin (n - 2) → ℝ :=
  (normalizedDomainArityHomeomorph n hn).symm d

theorem source_domain_domainParameter {n : ℕ} (hn : 2 ≤ n) (d₀ d : NormalizedDomain n) :
    (harmonicNormalizedSource hn d₀).domain (domainParameter hn d) = d.val := by
  rw [harmonicNormalizedSource_domain, harmonicNormalizedDomainChart_apply, domainParameter,
    Homeomorph.apply_symm_apply]

theorem domainParameter_self {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) :
    domainParameter hn d₀ = harmonicNormalizedSourceCenter hn d₀ := by
  unfold domainParameter harmonicNormalizedSourceCenter
  rfl

theorem continuous_domainParameter {n : ℕ} (hn : 2 ≤ n) : Continuous (domainParameter hn) :=
  (normalizedDomainArityHomeomorph n hn).symm.continuous

variable {G φ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- The chart is centred at the universal solution `s`. -/
@[expose] def ChartCentredAt (c : SelectedUniversalChart G φ hn X)
    (s : UniversalSolution G φ hn X) : Prop :=
  c.a = s.a ∧ c.d₀ = s.d ∧ c.u₀ = s.u.toFun ∧ HEq c.x s.x ∧ HEq c.z s.z

/-- **Exact zeros**: every point of the region whose transported tube map is (on the surface) a
native polygon of `D⋆ param` with the chart's chords is a zero of the section at `param`. -/
@[expose] def ChartExactZeros (c : SelectedUniversalChart G φ hn X) : Prop :=
  ∀ b ∈ c.region, ∀ param : Λ,
    ∀ w : Floer.Polygon ((selectedGeometry G φ param).polygonData n X
        ((harmonicNormalizedSource hn c.d₀).domain b.2))
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ c.a).endPaths X c.x c.z),
    EqOn w.toFun (c.T.map b.1 ∘ (harmonicNormalizedSource hn c.d₀).discTransportInverse b.2)
      ((harmonicNormalizedSource hn c.d₀).domain b.2).surface →
    c.sectionMap (param, b) = 0

private theorem heq_apply {a a' : Λ} (h : a = a')
    {f : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {f' : ∀ i : Fin n, (selectedGeometry G φ a').Generators (X i.castSucc) (X i.succ)}
    (hf : HEq f f') (i : Fin n) : HEq (f i) (f' i) := by
  subst h
  rw [eq_of_heq hf]

/-- **Chord bookkeeping**: a solution of the profile of the centre has the transported centre
chords. -/
theorem chords_of_profile (c : SelectedUniversalChart G φ hn X)
    (s₀ s : UniversalSolution G φ hn X) (hc : ChartCentredAt c s₀) (hp : s.profile = s₀.profile) :
    (∀ i, s.x i = selectedGeneratorsSeedEquiv G φ c.a s.a _ _ (c.x i)) ∧
      s.z = selectedGeneratorsSeedEquiv G φ c.a s.a _ _ c.z := by
  obtain ⟨ha, -, -, hx, hz⟩ := hc
  simp only [UniversalSolution.profile, Prod.mk.injEq] at hp
  obtain ⟨hpx, hpz⟩ := hp
  constructor
  · intro i
    have h1 := congrFun hpx i
    simp only [selectedGeneratorsSeedEquiv_apply] at h1 ⊢
    apply eq_of_heq
    have hs : HEq (s.x i) (s₀.x i) :=
      (cast_heq _ _).symm.trans ((heq_of_eq h1).trans (cast_heq _ _))
    exact hs.trans ((heq_apply ha.symm hx.symm i).trans (cast_heq _ _).symm)
  · simp only [selectedGeneratorsSeedEquiv_apply] at hpz ⊢
    apply eq_of_heq
    have hs : HEq s.z s₀.z := (cast_heq _ _).symm.trans ((heq_of_eq hpz).trans (cast_heq _ _))
    exact hs.trans (hz.symm.trans (cast_heq _ _).symm)

private theorem exists_polygon_of_eq (a : Λ) {d d' : PolygonDomain n} (hd : d' = d)
    {e e' : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)} (he : e = e')
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e) :
    ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d')
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e', w.toFun = u.toFun := by
  subst hd
  subst he
  exact ⟨u, rfl⟩

variable (G φ)

/-- **Centre parity charts (named input, package C3 with exact zeros).** -/
@[expose] def SelectedExactParityCharts : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X),
    ∃ c : SelectedUniversalChart G φ hn X, ChartCentredAt c s₀ ∧ ChartExactZeros c ∧ c.CentreParity

/-- **Tube recovery (named input, the analytic core of package 3).** For every selected universal
chart centred at `s₀`, the solutions of the profile of `s₀` near `s₀` have tube coordinates `ξ`
over the reference domain with `‖ξ‖ < ε` in `W^{1,4}_{δ⋆}`, whose transported tube map is the
solution on its surface. -/
@[expose] def SelectedTubeRecovery : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (c : SelectedUniversalChart G φ hn X)
    (s₀ : UniversalSolution G φ hn X), ChartCentredAt c s₀ → ∀ ε > (0 : ℝ),
    ∀ᶠ s in 𝓝 s₀, s.profile = s₀.profile → ∃ ξ : c.W, ‖ξ‖ < ε ∧
      EqOn (c.T.map ξ ∘ (harmonicNormalizedSource hn c.d₀).discTransportInverse
        (domainParameter hn s.d)) s.u.toFun s.d.val.surface

/-- **Local universal coverage from centre parity charts and tube recovery.** -/
theorem selectedLocalCoverage_of_exact (hP : SelectedExactParityCharts G φ)
    (hR : SelectedTubeRecovery G φ) : SelectedLocalCoverage G φ := by
  intro n hn X s₀
  obtain ⟨c, hc, hex, hpar⟩ := hP n hn X s₀
  refine ⟨c, hpar, ?_⟩
  have hU : c.U ∈ 𝓝 (c.a, ((0 : c.W), harmonicNormalizedSourceCenter hn c.d₀)) :=
    c.isOpen_U.mem_nhds c.centre_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have ha₀ := hc.1
  have hd₀ := hc.2.1
  have ha : ∀ᶠ s in 𝓝 s₀, dist s.a c.a < r := by
    have h := (UniversalSolution.continuous_a (G := G) (φ := φ) (hn := hn) (X := X)).continuousAt
      (x := s₀)
    rw [ha₀]
    exact h.eventually_mem (ball_mem_nhds _ hr)
  have hp : ∀ᶠ s in 𝓝 s₀, dist (domainParameter hn s.d)
      (harmonicNormalizedSourceCenter hn c.d₀) < r := by
    have h := ((continuous_domainParameter hn).comp
      (UniversalSolution.continuous_d (G := G) (φ := φ) (hn := hn) (X := X))).continuousAt
      (x := s₀)
    rw [hd₀, ← domainParameter_self]
    exact h.eventually_mem (ball_mem_nhds _ hr)
  filter_upwards [ha, hp, hR n hn X c s₀ hc r hr] with s has hps hrec hprof
  obtain ⟨ξ, hξ, hEq⟩ := hrec hprof
  have hbU : (s.a, (ξ, domainParameter hn s.d)) ∈ c.U := by
    apply hball
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right]
    exact ⟨has, hξ, hps⟩
  have hbR : (ξ, domainParameter hn s.d) ∈ c.region := (c.U_subset hbU).2
  obtain ⟨hx, hz⟩ := chords_of_profile c s₀ s hc hprof
  have hdom : (harmonicNormalizedSource hn c.d₀).domain (domainParameter hn s.d) = s.d.val :=
    source_domain_domainParameter hn c.d₀ s.d
  refine ⟨(ξ, domainParameter hn s.d), hbU, ?_, hx, hz, hdom, hEq⟩
  have hends : (selectedGeometry G φ s.a).endPaths X s.x s.z =
      (selectedGeometry G φ c.a).endPaths X c.x c.z := by
    rw [show s.x = fun i ↦ selectedGeneratorsSeedEquiv G φ c.a s.a _ _ (c.x i) from funext hx, hz,
      selectedGeometry_endPaths_seed]
  obtain ⟨w, hw⟩ := exists_polygon_of_eq (G := G) (φ := φ) s.a hdom hends s.u
  refine hex _ hbR s.a w ?_
  intro y hy
  rw [hdom] at hy
  rw [hw]
  exact (hEq hy).symm

/-- **Universal coverage from centre parity charts and tube recovery.** -/
theorem selectedUniversalCoverage_of_exact (hP : SelectedExactParityCharts G φ)
    (hR : SelectedTubeRecovery G φ) : SelectedUniversalCoverage G φ :=
  selectedUniversalCoverage_of_localCoverage G φ (selectedLocalCoverage_of_exact G φ hP hR)

end JainFirst.Unconditional.Polygon.Cover
