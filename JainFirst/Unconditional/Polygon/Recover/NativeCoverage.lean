module

public import JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart

/-!
# Local coverage from recovery for the SAME native chart (package R4, assembly; intermediate)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9 (the regular zero set of the
section in the weighted chart is a local chart of the moduli space); McDuff–Salamon, *J-holomorphic
curves and symplectic topology*, ch. 3 (every nearby solution is a zero of the section in the chart).

* `SelectedNativeChart.RecoversNear c`: every solution of the profile of the centre `s₀` near `s₀`
  (topology of `Cover.UniversalSolution`: seed, angles, filled map) has a tube coordinate `ξ` of the
  native chart `c`, as small as wanted in `W^{1,4}_{δ⋆}`, whose transported tube map is the solution.
  This is recovery for the literal constructed chart (NOT `Cover.SelectedTubeRecovery` over all
  bare charts). Proved for every native chart in `Recover/Recovery.lean`
  (`SelectedNativeChart.recoversNear`).
* `SelectedNativeChart.coversNear`: exact zeros of `c` (`c.exact`) and `RecoversNear c` give that
  `c.toUniversalChart` covers every nearby solution of the same profile (`Centre.SelectedUniversalChart.Covers`).
* `selectedLocalCoverage_of_nativeCharts`: if at every centre SOME native chart has the centre parity
  and recovers (parity and recovery for the same existentially chosen chart, exact zeros by
  construction), then `Cover.SelectedLocalCoverage G φ`, hence `Cover.SelectedUniversalCoverage G φ`
  (`selectedUniversalCoverage_of_nativeCharts`). INTERMEDIATE here: parity and recovery are named
  hypotheses; recovery is discharged in `Recover/Recovery.lean`, parity (package C3) is open.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- **Recovery for the native chart centred at `s₀`** (open: packages R2–R3). -/
def _root_.JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.RecoversNear
    {s₀ : UniversalSolution G φ hn X} (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) :
    Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, s.profile = s₀.profile → ∃ ξ : c.model.W, ‖ξ‖ < ε ∧
    EqOn (c.model.T.map ξ ∘ (harmonicNormalizedSource hn s₀.d).discTransportInverse
      (domainParameter hn s.d)) s.u.toFun s.d.val.surface

private theorem exists_polygon_of_eq' (a : Λ) {d d' : PolygonDomain n} (hd : d' = d)
    {e e' : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)} (he : e = e')
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e) :
    ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d')
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e', w.toFun = u.toFun := by
  subst hd
  subst he
  exact ⟨u, rfl⟩

/-- **Coverage by the native chart from its own recovery** (exact zeros by construction). -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.coversNear
    {s₀ : UniversalSolution G φ hn X} (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u)
    (hrec : c.RecoversNear) :
    ∀ᶠ s in 𝓝 s₀, s.profile = s₀.profile → c.toUniversalChart.Covers s.a s.d.val s.x s.z s.u := by
  have hc : ChartCentredAt c.toUniversalChart s₀ := c.toUniversalChart_centredAt
  have hex : ChartExactZeros c.toUniversalChart := c.toUniversalChart_exactZeros
  have hU : c.U ∈ 𝓝 (s₀.a, ((0 : c.model.W), harmonicNormalizedSourceCenter hn s₀.d)) :=
    c.isOpen_U.mem_nhds c.centre_mem_U
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have ha : ∀ᶠ s in 𝓝 s₀, dist s.a s₀.a < r :=
    (UniversalSolution.continuous_a (G := G) (φ := φ) (hn := hn) (X := X)).continuousAt.eventually_mem
      (ball_mem_nhds _ hr)
  have hp : ∀ᶠ s in 𝓝 s₀, dist (domainParameter hn s.d)
      (harmonicNormalizedSourceCenter hn s₀.d) < r := by
    have h := ((continuous_domainParameter hn).comp
      (UniversalSolution.continuous_d (G := G) (φ := φ) (hn := hn) (X := X))).continuousAt
      (x := s₀)
    rw [← domainParameter_self]
    exact h.eventually_mem (ball_mem_nhds _ hr)
  filter_upwards [ha, hp, hrec r hr] with s has hps hrec' hprof
  obtain ⟨ξ, hξ, hEq⟩ := hrec' hprof
  have hbU : (s.a, (ξ, domainParameter hn s.d)) ∈ c.U := by
    apply hball
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right]
    exact ⟨has, hξ, hps⟩
  have hbR : (ξ, domainParameter hn s.d) ∈ c.toUniversalChart.region := (c.U_subset hbU).2
  obtain ⟨hx, hz⟩ := chords_of_profile c.toUniversalChart s₀ s hc hprof
  have hdom : (harmonicNormalizedSource hn s₀.d).domain (domainParameter hn s.d) = s.d.val :=
    source_domain_domainParameter hn s₀.d s.d
  refine ⟨(ξ, domainParameter hn s.d), hbU, ?_, hx, hz, hdom, hEq⟩
  have hends : (selectedGeometry G φ s.a).endPaths X s.x s.z =
      (selectedGeometry G φ s₀.a).endPaths X s₀.x s₀.z := by
    have hz' : s.z = selectedGeneratorsSeedEquiv G φ s₀.a s.a _ _ s₀.z := hz
    rw [show s.x = fun i ↦ selectedGeneratorsSeedEquiv G φ s₀.a s.a _ _ (s₀.x i) from funext hx, hz',
      selectedGeometry_endPaths_seed]
  obtain ⟨w, hw⟩ := exists_polygon_of_eq' (G := G) (φ := φ) s.a hdom hends s.u
  refine hex _ hbR s.a w ?_
  intro y hy
  have hy' : y ∈ s.d.val.surface := by
    rw [← hdom]
    exact hy
  rw [hw]
  exact (hEq hy').symm

variable (G φ)

/-- **Native charts with parity and recovery (named input)**: at every universal solution some
native chart centred there has the centre parity and recovers the nearby solutions. -/
def SelectedNativeCharts : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X),
    ∃ c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u, c.CentreParity ∧ c.RecoversNear

/-- **Local coverage from native charts with parity and recovery** (same chart for exact zeros,
parity and recovery). INTERMEDIATE: `SelectedNativeCharts` is the remaining hypothesis. -/
theorem selectedLocalCoverage_of_nativeCharts (h : SelectedNativeCharts G φ) :
    SelectedLocalCoverage G φ := by
  intro n hn X s₀
  obtain ⟨c, hpar, hrec⟩ := h n hn X s₀
  exact ⟨c.toUniversalChart, hpar, c.coversNear hrec⟩

/-- **Universal coverage from native charts with parity and recovery.** -/
theorem selectedUniversalCoverage_of_nativeCharts (h : SelectedNativeCharts G φ) :
    SelectedUniversalCoverage G φ :=
  selectedUniversalCoverage_of_localCoverage G φ (selectedLocalCoverage_of_nativeCharts G φ h)

/-- **The two named inputs separately**: parity and recovery for every native chart give the
native-chart input (charts exist at every centre: `exists_selectedNativeChart`). -/
theorem selectedNativeCharts_of_forall
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity)
    (hrec : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.RecoversNear) :
    SelectedNativeCharts G φ := by
  intro n hn X s₀
  obtain ⟨c⟩ := exists_selectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u
  exact ⟨c, hpar n hn X s₀ c, hrec n hn X s₀ c⟩

end JainFirst.Unconditional.Polygon.Recover
