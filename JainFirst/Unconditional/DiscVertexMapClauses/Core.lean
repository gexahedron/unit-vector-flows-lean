module

public import JainFirst.Unconditional.DiscVertexMapClauses.Identify
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
public import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Disc-vertex map clauses (C, local core): smooth convergence through a moving disc read

Blueprint action `ordinary-low-dimensional-compactification--disc-vertex-map-clauses`.

* `contDiffAt_discToUpper`: `discToUpper` is smooth off the node flag `1`.
* `tendstoUniformlyOn_of_iteratedFDerivWithin_zero`: the `0`-th within derivatives carry the values.
* `eventually_mapsTo_of_isInducing`: if `e ∘ F n → e ∘ F₀` uniformly on a compact `K` for an inducing
  `e`, then `F n` eventually maps `K` into every open set containing `F₀ K`. This is the only use of
  the embedding parameter `e` of a first-bubble witness: its `embedded_jets` at order `0` give the
  convergence of the rescaled maps in `M` itself, which the chart jets alone do not record.
* `tendstoUniformlyOn_discRead_core` (**local core**): maps `F n → F₀` on the closed upper half-plane
  (in `M`, and in every chart with every within derivative), read through a sphere chart `ρ`, the
  disc coordinate `ζ = discToUpper (affineRead ρ x)` and the moving coordinate change
  `Θ(q n, ζ)` (`q n → 0`), converge with every within derivative on `{x | ρ x ∈ Λ}`
  (`Λ ⊆ closedDisc \ {1}`), uniformly on compacts. The proof is the local argument of
  `PuncturedLevels.allChart_off_core`: near each point `ρ` is a Möbius map, the preimage of `Λ` has
  unique derivatives (`uniqueDiffOn_preimage_affineRead`), a closed half-disc around `ζ` stays in the
  chart, the tube lemma bounds the parameter window of `Θ`, and the moving composition
  `tendstoUniformlyOn_iteratedFDerivWithin_comp_moving` transports the jets.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscVertexMapClauses

open JainFirst.Floer JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscWindowData
  JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The upper half-plane coordinate of the disc is smooth off the node flag `1`. -/
theorem contDiffAt_discToUpper {z : ℂ} (hz : z ≠ 1) : ContDiffAt ℝ ∞ discToUpper z := by
  have h : ContDiffAt ℂ ∞ (fun z : ℂ ↦ Complex.I * (1 + z) / (1 - z)) z :=
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 (Ne.symm hz))
  exact h.restrict_scalars ℝ

/-- Uniform convergence of the `0`-th within derivatives is uniform convergence of the maps. -/
theorem tendstoUniformlyOn_of_iteratedFDerivWithin_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℕ → ℂ → W} {g : ℂ → W} {s K : Set ℂ}
    (h : TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ 0 (f n) s)
      (iteratedFDerivWithin ℝ 0 g s) atTop K) :
    TendstoUniformlyOn f g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  have h1 := hn x hx
  rwa [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, comp_apply,
    comp_apply, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm] at h1

/-- **Values in an open set through an inducing map.** If `e ∘ F n → e ∘ F₀` uniformly on a compact
set `K` for an inducing `e`, and `F₀` is continuous on `K` with `F₀ K ⊆ U` open, then eventually
`F n K ⊆ U`. -/
theorem eventually_mapsTo_of_isInducing {M W : Type*} [TopologicalSpace M] [NormedAddCommGroup W]
    {e : M → W} (he : IsInducing e) {F : ℕ → ℂ → M} {F₀ : ℂ → M} {K : Set ℂ} (hK : IsCompact K)
    (hF₀ : ContinuousOn F₀ K)
    (hconv : TendstoUniformlyOn (fun n ↦ e ∘ F n) (e ∘ F₀) atTop K) {U : Set M} (hU : IsOpen U)
    (hKU : MapsTo F₀ K U) : ∀ᶠ n in atTop, MapsTo (F n) K U := by
  obtain ⟨O, hO, hOU⟩ := he.isOpen_iff.1 hU
  have hcK : IsCompact ((e ∘ F₀) '' K) :=
    hK.image_of_continuousOn (he.continuous.comp_continuousOn hF₀)
  obtain ⟨δ, hδ, hthick⟩ := hcK.exists_thickening_subset_open hO (by
    rintro _ ⟨x, hx, rfl⟩
    have h := hKU hx
    rw [← hOU] at h
    exact h)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv δ hδ] with n hn x hx
  have hmem : e (F n x) ∈ O := hthick (Metric.mem_thickening_iff.2
    ⟨e (F₀ x), mem_image_of_mem _ hx, by rw [dist_comm]; exact hn x hx⟩)
  rw [← hOU]
  exact hmem

section Core

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Local core (C).** Maps `F n → F₀` on the closed upper half-plane (values in `M` in the sense
of `hC0`, every chart jet within the half-plane, `F n` smooth on compacts eventually), a real
`κ`, scales `q n → 0`, a locus `Λ ⊆ closedDisc \ {1}` with unique derivatives, a sphere chart `ρ`
and a compact `K` with `ρ K ⊆ Λ`. Any source maps `G n` that agree on `{x | ρ x ∈ Λ}` with the
chart value of `F n` at `Θ(q n, ζ(x))` (`ζ(x) = discToUpper (affineRead ρ x)`) as soon as `ζ(x)` is
bounded, and any target `g` equal there to the chart value of `F₀` at `ζ(x)`, converge with all
within derivatives on `{x | ρ x ∈ Λ}`, uniformly on `K`. -/
theorem tendstoUniformlyOn_discRead_core (Fn : ℕ → ℂ → M) (F₀ : ℂ → M) (q : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0)) {κ : ℂ} (hκ : κ.im = 0)
    (hF₀ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F₀ boundaryHalfPlane)
    (hFs : ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane →
      ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Fn n) K)
    (hC0 : ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane → ∀ U : Set M, IsOpen U →
      MapsTo F₀ K U → ∀ᶠ n in atTop, MapsTo (Fn n) K U)
    (hjets : ∀ (y : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ Fn n) boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt I y ∘ F₀) boundaryHalfPlane) atTop
      (boundaryHalfPlane ∩ F₀ ⁻¹' (extChartAt I y).source))
    {Λ : Set ℂ} (hΛ : Λ ⊆ closedDisc \ {1}) (hΛu : UniqueDiffOn ℝ Λ)
    (ρ : SphereAutomorphism) {K : Set ℂ} (hK : IsCompact K)
    (hKΛ : ∀ x ∈ K, ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ)
    (y : M) (hy : ∀ x ∈ K, F₀ (discToUpper (affineRead ρ x)) ∈ (extChartAt I y).source)
    (G : ℕ → ℂ → E) (g : ℂ → E)
    (hid : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ x : ℂ,
      ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ →
      ‖discToUpper (affineRead ρ x)‖ < R →
      G n x = extChartAt I y (Fn n (coordChange κ (q n, discToUpper (affineRead ρ x)))))
    (htgt : ∀ x : ℂ, ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ →
      g x = extChartAt I y (F₀ (discToUpper (affineRead ρ x))))
    (k : ℕ) :
    TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (G n)
        {x : ℂ | ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ})
      (iteratedFDerivWithin ℝ k g
        {x : ℂ | ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ}) atTop K := by
  set S : Set ℂ := {x : ℂ | ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ} with hSdef
  set Hp : Set ℂ := boundaryHalfPlane with hHp
  set ψ := affineRead ρ with hψ
  set Wρ : Set ℂ := {x | ρ (x : OnePoint ℂ) ≠ OnePoint.infty} with hWρ
  have hWo : IsOpen Wρ := isOpen_finite_sphere ρ
  have hSW' : ∀ x ∈ S, x ∈ Wρ := by
    intro x hx he
    obtain ⟨z, -, hz⟩ := hx
    exact OnePoint.coe_ne_infty z (hz.trans he)
  have hSW : ∀ x ∈ Wρ, (x ∈ S ↔ ψ x ∈ Λ) := by
    intro x hx
    change ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ ↔ _
    rw [coe_affineRead ρ hx]
    constructor
    · rintro ⟨z, hz, he⟩
      have hzψ : z = ψ x := OnePoint.coe_injective he
      rwa [← hzψ]
    · exact fun h ↦ ⟨_, h, rfl⟩
  have hHu : UniqueDiffOn ℝ Hp := TauCeti.uniqueDiffOn_setOfPred_le_im 0
  have hHc : IsClosed Hp := isClosed_le continuous_const Complex.continuous_im
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
  intro U hU x0 hx0
  have hx0W := hSW' x0 (hKΛ x0 hx0)
  set z0 := ψ x0 with hz0def
  have hz0 : z0 ∈ Λ := (hSW x0 hx0W).1 (hKΛ x0 hx0)
  have hz0D : z0 ∈ closedDisc := (hΛ hz0).1
  have hz01 : z0 ≠ 1 := (hΛ hz0).2
  set ζ0 := discToUpper z0 with hζ0def
  have hζ0 : ζ0 ∈ Hp := discToUpper_im_nonneg hz0D
  have hσz0 : ρ.symm (z0 : OnePoint ℂ) ≠ OnePoint.infty := by
    rw [hz0def, ← coe_affineRead ρ hx0W, Diffeomorph.symm_apply_apply]
    exact OnePoint.coe_ne_infty x0
  -- A closed half-disc around `ζ0` on which the limit stays in the chart.
  obtain ⟨ε1, hε1, hε1src⟩ : ∃ ε1 > 0, ∀ ζ ∈ Hp ∩ ball ζ0 ε1,
      F₀ ζ ∈ (extChartAt I y).source := by
    have hcont : ContinuousWithinAt F₀ Hp ζ0 := hF₀.continuousOn ζ0 hζ0
    have hev := hcont.preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source y).mem_nhds (hy x0 hx0))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    exact ⟨ε, hε, fun ζ hζ ↦ hball ⟨hζ.2, hζ.1⟩⟩
  set ρ1 := ε1 / 2 with hρ1def
  have hρ1 : 0 < ρ1 := half_pos hε1
  set t : Set ℂ := Hp ∩ ball ζ0 ρ1 with htdef
  set L : Set ℂ := Hp ∩ closedBall ζ0 (ρ1 / 2) with hLdef
  set L' : Set ℂ := Hp ∩ closedBall ζ0 ρ1 with hL'def
  have hLc : IsCompact L := (isCompact_closedBall _ _).inter_left hHc
  have hL'c : IsCompact L' := (isCompact_closedBall _ _).inter_left hHc
  have hLt : L ⊆ t := fun ζ hζ ↦
    ⟨hζ.1, mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hζ.2) (half_lt_self hρ1))⟩
  have htL' : t ⊆ L' := fun ζ hζ ↦ ⟨hζ.1, ball_subset_closedBall hζ.2⟩
  have hL'src : ∀ ζ ∈ L', F₀ ζ ∈ (extChartAt I y).source := fun ζ hζ ↦
    hε1src ζ ⟨hζ.1, closedBall_subset_ball (half_lt_self hε1) hζ.2⟩
  have hLsrc : L ⊆ Hp ∩ F₀ ⁻¹' (extChartAt I y).source := fun ζ hζ ↦
    ⟨hζ.1, hL'src ζ (htL' (hLt hζ))⟩
  have htU : UniqueDiffOn ℝ t := hHu.inter isOpen_ball
  -- The chart jets on `L`, within `t`.
  have hconv : ∀ i, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ i (extChartAt I y ∘ Fn n) t)
      (iteratedFDerivWithin ℝ i (extChartAt I y ∘ F₀) t) atTop L := by
    intro i
    have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hLc).1
      ((hjets y i).mono hLsrc)
    have heq : ∀ (f : ℂ → E) (ζ : ℂ), ζ ∈ L →
        iteratedFDerivWithin ℝ i f t ζ = iteratedFDerivWithin ℝ i f Hp ζ :=
      fun f ζ hζ ↦ iteratedFDerivWithin_inter_open isOpen_ball (hLt hζ).2
    exact (h.congr (Eventually.of_forall fun n ζ hζ ↦ (heq _ ζ hζ).symm)).congr_right
      fun ζ hζ ↦ (heq _ ζ hζ).symm
  -- Smoothness of the chart compositions on `t`.
  have hsmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (extChartAt I y ∘ Fn n) t := by
    filter_upwards [hFs L' hL'c inter_subset_left,
      hC0 L' hL'c inter_subset_left _ (isOpen_extChartAt_source y) hL'src] with n hn hmaps
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (extChartAt I y ∘ Fn n) t :=
      (contMDiffOn_extChartAt (x := y)).comp (hn.mono htL')
        (fun ζ hζ ↦ by rw [← extChartAt_source (I := I)]; exact hmaps (htL' hζ))
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hsmooth0 : ContDiffOn ℝ ∞ (extChartAt I y ∘ F₀) t := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (extChartAt I y ∘ F₀) t :=
      (contMDiffOn_extChartAt (x := y)).comp (hF₀.mono inter_subset_left)
        (fun ζ hζ ↦ by rw [← extChartAt_source (I := I)]; exact hL'src ζ (htL' hζ))
    exact contMDiffOn_iff_contDiffOn.1 h1
  -- The source neighbourhood of `x0`.
  obtain ⟨ε₂, hε₂, hε₂b⟩ : ∃ ε₂ > 0,
      ball z0 ε₂ ⊆ {z : ℂ | z ≠ 1} ∩ discToUpper ⁻¹' ball ζ0 (ρ1 / 4) := by
    have hc := (contDiffAt_discToUpper hz01).continuousAt
    have h1 : {z : ℂ | z ≠ 1} ∩ discToUpper ⁻¹' ball ζ0 (ρ1 / 4) ∈ 𝓝 z0 :=
      inter_mem (isOpen_ne.mem_nhds hz01)
        (hc.preimage_mem_nhds (ball_mem_nhds ζ0 (by positivity)))
    exact Metric.mem_nhds_iff.1 h1
  set B : Set ℂ := {z : ℂ | ρ.symm (z : OnePoint ℂ) ≠ OnePoint.infty} ∩ ball z0 ε₂ with hBdef
  have hBo : IsOpen B := (isOpen_finite_sphere ρ.symm).inter isOpen_ball
  set s : Set ℂ := {x | x ∈ Wρ ∧ ψ x ∈ Λ ∩ B} with hsdef
  have hsU : UniqueDiffOn ℝ s :=
    uniqueDiffOn_preimage_affineRead ρ hΛu hWo (fun x hx ↦ hx) hBo (fun z hz ↦ hz.1)
  have hψc : ContinuousOn ψ Wρ := fun x hx ↦
    (Extraction.contDiffAt_affineRead ρ hx).continuousAt.continuousWithinAt
  set O := Wρ ∩ ψ ⁻¹' B with hOdef
  have hOo : IsOpen O := hψc.isOpen_inter_preimage hWo hBo
  have hx0O : x0 ∈ O := ⟨hx0W, hσz0, mem_ball_self hε₂⟩
  have hsSO : s = S ∩ O := by
    ext x
    constructor
    · rintro ⟨hx, hxs, hxB⟩
      exact ⟨(hSW x hx).2 hxs, hx, hxB⟩
    · rintro ⟨hxS, hx, hxB⟩
      exact ⟨hx, (hSW x hx).1 hxS, hxB⟩
  -- The parameter window of the coordinate change.
  set C : Set ℂ := closedBall ζ0 (ρ1 / 4) with hCdef
  obtain ⟨r0, hr0, hr0P⟩ : ∃ r0 > 0, ∀ ⦃r : ℝ⦄, dist r 0 < r0 → ∀ ζ ∈ C,
      (r, ζ) ∈ coordDomain κ ∧ coordChange κ (r, ζ) ∈ ball ζ0 (ρ1 / 2) := by
    have hopen : IsOpen (coordDomain κ ∩ coordChange κ ⁻¹' ball ζ0 (ρ1 / 2)) :=
      (contDiffOn_coordChange κ).continuousOn.isOpen_inter_preimage (isOpen_coordDomain κ)
        isOpen_ball
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ ζ ∈ C,
        (r, ζ) ∈ coordDomain κ ∧ coordChange κ (r, ζ) ∈ ball ζ0 (ρ1 / 2) := by
      refine (isCompact_closedBall ζ0 (ρ1 / 4)).eventually_forall_of_forall_eventually
        fun ζ hζ ↦ ?_
      have hmem : ((0 : ℝ), ζ) ∈ coordDomain κ ∩ coordChange κ ⁻¹' ball ζ0 (ρ1 / 2) := by
        refine ⟨mem_coordDomain_zero κ ζ, ?_⟩
        change coordChange κ (0, ζ) ∈ ball ζ0 (ρ1 / 2)
        rw [coordChange_zero]
        exact mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hζ) (by linarith))
      exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp ↦ hp
    exact Metric.eventually_nhds_iff.1 hev
  set Ω : Set ℝ := ball (0 : ℝ) r0 with hΩdef
  set Φ : ℝ × ℂ → ℂ := fun p ↦ coordChange κ (p.1, discToUpper (ψ p.2)) with hΦdef
  have hsC : ∀ x ∈ s, discToUpper (ψ x) ∈ C := fun x hx ↦
    ball_subset_closedBall (hε₂b hx.2.2.2).2
  have hs1 : ∀ x ∈ s, ψ x ≠ 1 := fun x hx ↦ (hε₂b hx.2.2.2).1
  have hΦdom : ∀ p ∈ Ω ×ˢ s, (p.1, discToUpper (ψ p.2)) ∈ coordDomain κ := fun p hp ↦
    (hr0P hp.1 _ (hsC _ hp.2)).1
  have hΦ : ContDiffOn ℝ ∞ Φ (Ω ×ˢ s) := by
    have hinner : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1, discToUpper (ψ p.2))) (Ω ×ˢ s) := by
      refine contDiff_fst.contDiffOn.prodMk fun p hp ↦ ?_
      have h1 : ContDiffAt ℝ ∞ (fun x ↦ discToUpper (ψ x)) p.2 :=
        (contDiffAt_discToUpper (hs1 _ hp.2)).comp p.2
          (Extraction.contDiffAt_affineRead ρ hp.2.1)
      exact (h1.comp p contDiffAt_snd).contDiffWithinAt
    exact (contDiffOn_coordChange κ).comp hinner hΦdom
  have hκdisc : ∀ x ∈ s, 0 ≤ (discToUpper (ψ x)).im := fun x hx ↦
    discToUpper_im_nonneg (hΛ hx.2.1).1
  have hΦt : MapsTo Φ (Ω ×ˢ s) t := fun p hp ↦
    ⟨im_coordChange_nonneg hκ (hκdisc _ hp.2) (hΦdom p hp),
      ball_subset_ball (half_le_self hρ1.le) (hr0P hp.1 _ (hsC _ hp.2)).2⟩
  obtain ⟨r', hr', hr'O⟩ := Metric.isOpen_iff.1 hOo x0 hx0O
  set K0 := K ∩ closedBall x0 (r' / 2) with hK0def
  have hK0 : IsCompact K0 := hK.inter_right isClosed_closedBall
  have hK0s : K0 ⊆ s := by
    intro x hx
    have hxO : x ∈ O := hr'O (closedBall_subset_ball (half_lt_self hr') hx.2)
    exact ⟨hxO.1, (hSW x hxO.1).1 (hKΛ x hx.1), hxO.2⟩
  have hΦL : ∀ r ∈ Ω, ∀ x ∈ K0, Φ (r, x) ∈ L := fun r hr x hx ↦
    ⟨im_coordChange_nonneg hκ (hκdisc _ (hK0s hx)) (hΦdom (r, x) ⟨hr, hK0s hx⟩),
      ball_subset_closedBall (hr0P hr _ (hsC _ (hK0s hx))).2⟩
  have hmain := tendstoUniformlyOn_iteratedFDerivWithin_comp_moving
    (f := fun n ↦ extChartAt I y ∘ Fn n) (f₀ := extChartAt I y ∘ F₀) isOpen_ball hK0 hK0s hsU
    htU hΦ hΦt hΦL hq (mem_ball_self hr0) hsmooth hsmooth0 hconv k
  -- Transfer to the original maps.
  set R : ℝ := ‖ζ0‖ + ρ1 / 4 + 1 with hRdef
  refine ⟨K0, inter_mem_nhdsWithin K (closedBall_mem_nhds x0 (half_pos hr')), ?_⟩
  filter_upwards [hmain U hU, hid R] with n hn hidn x hx
  have hxs := hK0s hx
  have hxO : x ∈ O := ⟨hxs.1, hxs.2.2⟩
  have hSs : ∀ f : ℂ → E, iteratedFDerivWithin ℝ k f S x = iteratedFDerivWithin ℝ k f s x :=
    fun f ↦ by rw [hsSO, iteratedFDerivWithin_inter_open hOo hxO]
  have e1 : iteratedFDerivWithin ℝ k g s x =
      iteratedFDerivWithin ℝ k (fun x ↦ (extChartAt I y ∘ F₀) (Φ (0, x))) s x := by
    refine iteratedFDerivWithin_congr (fun x' hx' ↦ ?_) hxs k
    have hS' : x' ∈ S := (hSW x' hx'.1).2 hx'.2.1
    rw [htgt x' hS']
    simp only [hΦdef, Function.comp_apply, coordChange_zero]
  have e2 : iteratedFDerivWithin ℝ k (G n) s x =
      iteratedFDerivWithin ℝ k (fun x ↦ (extChartAt I y ∘ Fn n) (Φ (q n, x))) s x := by
    refine iteratedFDerivWithin_congr (fun x' hx' ↦ ?_) hxs k
    have hS' : x' ∈ S := (hSW x' hx'.1).2 hx'.2.1
    have hR : ‖discToUpper (ψ x')‖ < R := by
      have h1 := mem_closedBall.1 (hsC x' hx')
      have h2 := norm_le_insert' (discToUpper (ψ x')) ζ0
      rw [← dist_eq_norm] at h2
      linarith
    rw [hidn x' hS' hR]
    rfl
  rw [hSs, hSs, e1, e2]
  exact hn x hx

end Core

end JainFirst.Unconditional.DiscVertexMapClauses
