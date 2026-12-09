module

public import JainFirst.Unconditional.Polygon.Regular.ZeroRecovery
public import JainFirst.Unconditional.Polygon.Regular.Residual

/-!
# A countable native cover inside the good recovery regions

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Proposition 3.2.1 and the
proof of Theorem 3.1.6 (countably many charts of the universal moduli space, each a chart of the
moduli space near every solution it contains); Seidel, *Fukaya categories and Picard–Lefschetz
theory*, §9k.

* `CentredChart.goodRadius c`: the radius of `SelectedNativeChart.exists_goodRecovery` (recovery
  at every zero of the chart in its universal neighbourhood whose domain parameter and value read
  are within it).
* `GoodCovers c t`: the universal solution `t` is represented in the chart `c` by a state `ξ` with
  `(t.a, (ξ, p(t))) ∈ U` inside the good radius.
* `goodCoversNear`: every native chart good-covers a neighbourhood of its centre (from
  `recoversNear`).
* **`exists_goodCover`**: a countable family of centred native charts for every stable profile,
  such that every universal solution has a chart of the family (centre of the same profile) that
  covers AND good-covers every solution of its profile in a neighbourhood. `GoodCover.toNativeCover`
  forgets the good part, so its regular parameters form a residual set
  (`GoodCover.residual_regularAt`).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

namespace CentredChart

/-- The good recovery radius of a centred native chart. -/
def goodRadius (c : CentredChart G φ hn X) : ℝ := Classical.choose c.2.exists_goodRecovery

theorem goodRadius_pos (c : CentredChart G φ hn X) : 0 < c.goodRadius :=
  (Classical.choose_spec c.2.exists_goodRecovery).1

theorem goodRadius_spec (c : CentredChart G φ hn X) :
    ∀ (s₁ : UniversalSolution G φ hn X) (ξ₁ : c.2.model.W),
      s₁.profile = c.1.profile →
      (s₁.a, (ξ₁, domainParameter hn s₁.d)) ∈ c.2.U →
      ‖domainParameter hn s₁.d - harmonicNormalizedSourceCenter hn c.1.d‖ +
          ‖c.2.model.T.read ξ₁‖ < c.goodRadius →
      EqOn (c.2.model.T.map ξ₁ ∘ (harmonicNormalizedSource hn c.1.d).discTransportInverse
        (domainParameter hn s₁.d)) s₁.u.toFun s₁.d.val.surface →
      ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₁, s.profile = s₁.profile → ∃ ξ : c.2.model.W,
        ‖ξ - ξ₁‖ < ε ∧ ‖domainParameter hn s.d - domainParameter hn s₁.d‖ < ε ∧
        c.2.model.sectionMap (s.a, (ξ, domainParameter hn s.d)) = 0 ∧
        EqOn (c.2.model.T.map ξ ∘ (harmonicNormalizedSource hn c.1.d).discTransportInverse
          (domainParameter hn s.d)) s.u.toFun s.d.val.surface :=
  (Classical.choose_spec c.2.exists_goodRecovery).2

end CentredChart

/-- **Good coverage**: `t` is represented in `c` by a state inside the universal neighbourhood and
inside the good recovery radius. -/
def GoodCovers (c : CentredChart G φ hn X) (t : UniversalSolution G φ hn X) : Prop :=
  ∃ ξ : c.2.model.W, (t.a, (ξ, domainParameter hn t.d)) ∈ c.2.U ∧
    ‖domainParameter hn t.d - harmonicNormalizedSourceCenter hn c.1.d‖ +
        ‖c.2.model.T.read ξ‖ < c.goodRadius ∧
    EqOn (c.2.model.T.map ξ ∘ (harmonicNormalizedSource hn c.1.d).discTransportInverse
      (domainParameter hn t.d)) t.u.toFun t.d.val.surface

/-- **Every native chart good-covers a neighbourhood of its centre.** -/
theorem goodCoversNear (s₀ : UniversalSolution G φ hn X)
    (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) :
    ∀ᶠ t in 𝓝 s₀, t.profile = s₀.profile → GoodCovers (⟨s₀, c⟩ : CentredChart G φ hn X) t := by
  set ρ := CentredChart.goodRadius (⟨s₀, c⟩ : CentredChart G φ hn X) with hρ
  have hρpos : 0 < ρ := CentredChart.goodRadius_pos _
  set p₀ := harmonicNormalizedSourceCenter hn s₀.d with hp₀
  have hU : c.U ∈ 𝓝 (s₀.a, ((0 : c.model.W), p₀)) := c.isOpen_U.mem_nhds c.centre_mem_U
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  set K := ‖c.model.T.read‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  set ε := min r (ρ / (2 * K)) with hε
  have hεpos : 0 < ε := lt_min hr (by positivity)
  have hεK : ε * K ≤ ρ / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right r (ρ / (2 * K))) hKpos.le
    rw [show ρ / (2 * K) * K = ρ / 2 by field_simp] at h
    exact h
  have hpar : Tendsto (fun s : UniversalSolution G φ hn X ↦ domainParameter hn s.d) (𝓝 s₀)
      (𝓝 p₀) := by
    rw [hp₀, ← domainParameter_self]
    exact ((continuous_domainParameter hn).comp
      (UniversalSolution.continuous_d (G := G) (φ := φ) (hn := hn) (X := X))).tendsto s₀
  have ha : ∀ᶠ s in 𝓝 s₀, dist s.a s₀.a < ε :=
    (UniversalSolution.continuous_a (G := G) (φ := φ) (hn := hn) (X := X)).continuousAt.eventually_mem
      (ball_mem_nhds _ hεpos)
  have hp : ∀ᶠ s in 𝓝 s₀, dist (domainParameter hn s.d) p₀ < ε :=
    hpar.eventually (ball_mem_nhds _ hεpos)
  filter_upwards [c.recoversNear ε hεpos, ha, hp] with t hrec hat hpt hprof
  obtain ⟨ξ, hξ, hEq⟩ := hrec hprof
  refine ⟨ξ, hball ?_, ?_, hEq⟩
  · rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_eq_norm (ξ : c.model.W) 0, sub_zero]
    exact max_lt (hat.trans_le (min_le_left _ _))
      (max_lt (hξ.trans_le (min_le_left _ _)) (hpt.trans_le (min_le_left _ _)))
  · have hread : ‖c.model.T.read ξ‖ ≤ ‖c.model.T.read‖ * ‖ξ‖ := c.model.T.read.le_opNorm ξ
    have h1 : ‖domainParameter hn t.d - p₀‖ < ε := by rw [← dist_eq_norm]; exact hpt
    have h2 : ‖c.model.T.read‖ * ‖ξ‖ ≤ ‖c.model.T.read‖ * ε :=
      mul_le_mul_of_nonneg_left hξ.le (ContinuousLinearMap.opNorm_nonneg _)
    have h3 : ε + ‖c.model.T.read‖ * ε = ε * K := by rw [hK]; ring
    change ‖domainParameter hn t.d - p₀‖ + ‖c.model.T.read ξ‖ < ρ
    linarith

/-- **A countable cover of a stable profile by native charts with good coverage.** -/
theorem exists_goodCover_profile (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → CentredChart G φ hn X),
      ∀ s : UniversalSolution G φ hn X, ∃ j, (c j).1.profile = s.profile ∧
        ∀ᶠ t in 𝓝 s, t.profile = s.profile →
          (c j).chart.Covers t.a t.d.val t.x t.z t.u ∧ GoodCovers (c j) t := by
  have hc : ∀ s₀ : UniversalSolution G φ hn X,
      Nonempty (SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) :=
    fun s₀ ↦ exists_selectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u
  let cs : UniversalSolution G φ hn X → CentredChart G φ hn X :=
    fun s₀ ↦ ⟨s₀, Classical.choice (hc s₀)⟩
  let P : CentredChart G φ hn X → UniversalSolution G φ hn X → Prop := fun c t ↦
    c.chart.Covers t.a t.d.val t.x t.z t.u ∧ GoodCovers c t
  have hcs : ∀ s₀, ∀ᶠ t in 𝓝 s₀, t.profile = s₀.profile → P (cs s₀) t := by
    intro s₀
    filter_upwards [centredChart_coversNearby s₀ (Classical.choice (hc s₀)),
      goodCoversNear s₀ (Classical.choice (hc s₀))] with t h1 h2 hprof
    exact ⟨h1 hprof, h2 hprof⟩
  have hP : ∀ Pr : Profile G φ X, ∃ T : Set (UniversalSolution G φ hn X), T.Countable ∧
      (∀ y ∈ T, y.profile = Pr) ∧
      ∀ t : UniversalSolution G φ hn X, t.profile = Pr → ∃ y ∈ T,
        ∀ᶠ t' in 𝓝 t, t'.profile = t.profile → P (cs y) t' := by
    intro Pr
    let S : Set (UniversalSolution G φ hn X) := {s | s.profile = Pr}
    let f : S → Set S := fun s ↦ interior {t : S | P (cs s.val) t.val}
    have hf : ∀ s, f s ∈ 𝓝 s := by
      intro s
      refine interior_mem_nhds.2 ?_
      have h := (continuous_subtype_val.tendsto s).eventually (hcs s.val)
      filter_upwards [h] with t ht
      exact ht ((show t.val.profile = Pr from t.property).trans
        (show s.val.profile = Pr from s.property).symm)
    obtain ⟨T, hT, hcov⟩ := TopologicalSpace.countable_cover_nhds hf
    refine ⟨Subtype.val '' T, hT.image _, ?_, fun t ht ↦ ?_⟩
    · rintro _ ⟨y, -, rfl⟩
      exact y.property
    have hmem : (⟨t, ht⟩ : S) ∈ ⋃ y ∈ T, f y := hcov ▸ mem_univ _
    obtain ⟨y, hy, hty⟩ := mem_iUnion₂.1 hmem
    refine ⟨y.val, mem_image_of_mem _ hy, ?_⟩
    have hN := mem_interior_iff_mem_nhds.1 hty
    obtain ⟨U, hU, hsub⟩ := (mem_nhds_subtype S _ _).1 hN
    filter_upwards [hU] with t' ht' hprof
    have hS : t' ∈ S := show t'.profile = Pr from hprof.trans ht
    exact hsub (show (⟨t', hS⟩ : S).val ∈ U from ht')
  choose T hT hTprof hTc using hP
  have : Countable (⋃ Pr : Profile G φ X, T Pr) := (countable_iUnion hT).to_subtype
  refine ⟨⋃ Pr : Profile G φ X, T Pr, inferInstance, fun j ↦ cs j.val, fun s ↦ ?_⟩
  obtain ⟨y, hy, hcov⟩ := hTc s.profile s rfl
  exact ⟨⟨y, mem_iUnion.2 ⟨s.profile, hy⟩⟩, hTprof _ y hy, hcov⟩

variable (G φ) in
/-- **A countable native cover with good coverage**, for every stable profile. -/
structure GoodCover where
  /-- The index type of the charts of each stable profile. -/
  ι : ∀ (n : ℕ), 2 ≤ n → (Fin (n + 1) → Label) → Type
  /-- Countably many charts per profile. -/
  countable : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label), Countable (ι n hn X)
  /-- The centred native charts. -/
  chart : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label), ι n hn X → CentredChart G φ hn X
  /-- Every universal solution has a chart (with a centre of its profile) covering and
  good-covering a neighbourhood of it. -/
  covers : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s : UniversalSolution G φ hn X),
    ∃ j, (chart n hn X j).1.profile = s.profile ∧
      ∀ᶠ t in 𝓝 s, t.profile = s.profile →
        (chart n hn X j).chart.Covers t.a t.d.val t.x t.z t.u ∧ GoodCovers (chart n hn X j) t

variable (G φ) in
/-- A good cover exists. -/
theorem nonempty_goodCover : Nonempty (GoodCover G φ) := by
  choose ι hι c hc using exists_goodCover_profile (G := G) (φ := φ)
  exact ⟨⟨ι, hι, c, hc⟩⟩

namespace GoodCover

variable (cov : GoodCover G φ)

/-- The underlying native cover. -/
def toNativeCover : NativeCover G φ where
  ι := cov.ι
  countable := cov.countable
  chart := cov.chart
  covers := fun n hn X s ↦ by
    obtain ⟨j, -, hj⟩ := cov.covers n hn X s
    exact ⟨j, by filter_upwards [hj] with t ht hprof using (ht hprof).1⟩

/-- Regular parameters of the good cover. -/
abbrev RegularAt (a : Λ) : Prop := cov.toNativeCover.RegularAt a

/-- **The regular parameters of the good cover form a residual set.** -/
theorem residual_regularAt : {a | cov.RegularAt a} ∈ residual Λ :=
  cov.toNativeCover.residual_regularAt

end GoodCover

end JainFirst.Unconditional.Polygon.Regular
