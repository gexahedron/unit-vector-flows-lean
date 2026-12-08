module

public import JainFirst.Unconditional.DiscVertexMapClauses.Core
public import JainFirst.Unconditional.NativeStripConvergence.Transfer

/-!
# Disc native convergence, T: smooth convergence through a moving reading

Blueprint action `collar-coverage--disc-native-convergence`.

Native convergence `ParametrizedConverges` gives, at each vertex, smooth convergence of the gauged maps
`G m = sol_m ∘ affineRead (r m)` to the component map `G₀` on its smooth locus `R ∩ U` (`R` closed with
unique derivatives, `U` open: the closed disc minus the punctures and node flags), in every chart and with
every within derivative. The strip-level reading of this action reads `G m` through a MOVING coordinate
`z ↦ Φ (q m, z)` of the closed strip or of the closed upper half-plane `S`, with parameters `q m → p`;
`Φ` is jointly smooth on an open set `W` (relative to `univ ×ˢ S`) and maps it into `R`.

* `eventually_mapsTo_of_tendstoUniformlyOn`: uniform convergence on a compact set keeps the values in every
  open neighbourhood of the limit values.
* `tendstoUniformlyOn_jets_moving_read` **(T)**: the read maps `F m`, equal to `G m (Φ (q m, ·))` on bounded
  parts of `S` eventually, converge to `F₀ = G₀ (Φ (p, ·))` with every chart derivative within `S`,
  uniformly on every compact `K ⊆ S` on which `Φ (p, ·)` lands in `U`. The proof is the local argument of
  `DiscVertexMapClauses.tendstoUniformlyOn_discRead_core`, for a general moving reading: around each point a
  closed half-ball of `R` stays in one chart of the limit, a product window of parameters and source points
  is mapped into it, and the published moving composition
  `DiscVertexMapClauses.tendstoUniformlyOn_iteratedFDerivWithin_comp_moving` transports the jets.
* `tendstoUniformlyOn_moving_read` **(T, values)**: on a compact manifold with `TwoPointCharts`, the same
  read maps converge uniformly in `M` (native convergence is chartwise only).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

open JainFirst.Unconditional.DiscVertexMapClauses JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Uniform convergence on a compact set, to a limit continuous there, eventually keeps the values in
every open set containing the limit values. -/
theorem eventually_mapsTo_of_tendstoUniformlyOn {X : Type*} [TopologicalSpace X] {F : ℕ → X → M}
    {F₀ : X → M} {K : Set X} (hK : IsCompact K) (hF₀ : ContinuousOn F₀ K)
    (h : TendstoUniformlyOn F F₀ atTop K) {V : Set M} (hV : IsOpen V) (hKV : MapsTo F₀ K V) :
    ∀ᶠ m in atTop, MapsTo (F m) K V := by
  obtain ⟨δ, hδ, hthick⟩ := (hK.image_of_continuousOn hF₀).exists_thickening_subset_open hV
    (image_subset_iff.2 hKV)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ hδ] with m hm x hx
  exact hthick (Metric.mem_thickening_iff.2 ⟨F₀ x, mem_image_of_mem _ hx, by
    rw [dist_comm]; exact hm x hx⟩)

/-- **(T) Smooth convergence through a moving reading.** Let `G m → G₀` on the smooth locus `R ∩ U`
(`R` closed with unique derivatives, `U` open): `G₀` smooth there, `G m` eventually smooth on its
compact subsets, uniform convergence in `M`, and convergence of every chart derivative within `R ∩ U`,
uniformly on compacts. Let `Φ` be smooth on `W ∩ univ ×ˢ S` (`W` open, `S` with unique derivatives) with
values in `R`, and `q m → p`. If `F m = G m (Φ (q m, ·))` on bounded parts of `S` eventually and
`F₀ = G₀ (Φ (p, ·))` where `(p, ·) ∈ W`, then every chart derivative within `S` of `F m` converges to
that of `F₀`, uniformly on every compact `K ⊆ S` with `{p} ×ˢ K ⊆ W` and `Φ (p, K) ⊆ U`. -/
theorem tendstoUniformlyOn_jets_moving_read {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : ℕ → ℂ → M) (G₀ : ℂ → M) {R U : Set ℂ} (hR : IsClosed R) (hRu : UniqueDiffOn ℝ R)
    (hU : IsOpen U) (hG₀ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ G₀ (R ∩ U))
    (hGs : ∀ K : Set ℂ, IsCompact K → K ⊆ R ∩ U →
      ∀ᶠ m in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (G m) K)
    (hC0 : ∀ K : Set ℂ, IsCompact K → K ⊆ R ∩ U → TendstoUniformlyOn G G₀ atTop K)
    (hjets : ∀ K : Set ℂ, IsCompact K → K ⊆ R ∩ U → ∀ y : M,
      (∀ ζ ∈ K, G₀ ζ ∈ (extChartAt I y).source) → ∀ k : ℕ,
      TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ G m) (R ∩ U))
        (iteratedFDerivWithin ℝ k (extChartAt I y ∘ G₀) (R ∩ U)) atTop K)
    (Φ : P × ℂ → ℂ) {W : Set (P × ℂ)} (hW : IsOpen W) {S : Set ℂ} (hSu : UniqueDiffOn ℝ S)
    (hΦ : ContDiffOn ℝ ∞ Φ (W ∩ univ ×ˢ S)) (hΦR : MapsTo Φ (W ∩ univ ×ˢ S) R)
    {q : ℕ → P} {p : P} (hq : Tendsto q atTop (𝓝 p))
    (F : ℕ → ℂ → M) (F₀ : ℂ → M)
    (hid : ∀ ρ : ℝ, ∀ᶠ m in atTop, ∀ z ∈ S, ‖z‖ < ρ → F m z = G m (Φ (q m, z)))
    (htgt : ∀ z ∈ S, (p, z) ∈ W → F₀ z = G₀ (Φ (p, z)))
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S) (hKW : ∀ z ∈ K, (p, z) ∈ W)
    (hKU : ∀ z ∈ K, Φ (p, z) ∈ U)
    (y : M) (hy : ∀ z ∈ K, F₀ z ∈ (extChartAt I y).source) (k : ℕ) :
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ F m) S)
      (iteratedFDerivWithin ℝ k (extChartAt I y ∘ F₀) S) atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
  intro V hV x0 hx0
  set ζ0 := Φ (p, x0) with hζ0def
  have hx0W : (p, x0) ∈ W ∩ univ ×ˢ S := ⟨hKW x0 hx0, mem_univ _, hKS hx0⟩
  have hζ0R : ζ0 ∈ R := hΦR hx0W
  have hζ0U : ζ0 ∈ U := hKU x0 hx0
  have hζ0src : G₀ ζ0 ∈ (extChartAt I y).source := by
    rw [← htgt x0 (hKS hx0) (hKW x0 hx0)]
    exact hy x0 hx0
  -- A closed half-ball of `R` around `ζ0` in `U`, on which the limit stays in the chart.
  obtain ⟨ε1, hε1, hε1U, hε1src⟩ : ∃ ε1 > 0, ball ζ0 ε1 ⊆ U ∧
      ∀ ζ ∈ R ∩ ball ζ0 ε1, G₀ ζ ∈ (extChartAt I y).source := by
    have hcont : ContinuousWithinAt G₀ (R ∩ U) ζ0 := hG₀.continuousOn ζ0 ⟨hζ0R, hζ0U⟩
    have hev := hcont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source y).mem_nhds hζ0src)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨ε', hε', hε'U⟩ := Metric.isOpen_iff.1 hU ζ0 hζ0U
    refine ⟨min ε ε', lt_min hε hε', (ball_subset_ball (min_le_right _ _)).trans hε'U,
      fun ζ hζ ↦ hball ⟨ball_subset_ball (min_le_left _ _) hζ.2, hζ.1,
        hε'U (ball_subset_ball (min_le_right _ _) hζ.2)⟩⟩
  set ρ1 := ε1 / 2 with hρ1def
  have hρ1 : 0 < ρ1 := half_pos hε1
  set t : Set ℂ := R ∩ ball ζ0 ρ1 with htdef
  set L : Set ℂ := R ∩ closedBall ζ0 (ρ1 / 2) with hLdef
  set L' : Set ℂ := R ∩ closedBall ζ0 ρ1 with hL'def
  have hLc : IsCompact L := (isCompact_closedBall _ _).inter_left hR
  have hL'c : IsCompact L' := (isCompact_closedBall _ _).inter_left hR
  have hL'ε1 : closedBall ζ0 ρ1 ⊆ ball ζ0 ε1 := closedBall_subset_ball (half_lt_self hε1)
  have hLt : L ⊆ t := fun ζ hζ ↦
    ⟨hζ.1, mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hζ.2) (half_lt_self hρ1))⟩
  have htL' : t ⊆ L' := fun ζ hζ ↦ ⟨hζ.1, ball_subset_closedBall hζ.2⟩
  have hL'src : ∀ ζ ∈ L', G₀ ζ ∈ (extChartAt I y).source := fun ζ hζ ↦
    hε1src ζ ⟨hζ.1, hL'ε1 hζ.2⟩
  have hL'RU : L' ⊆ R ∩ U := fun ζ hζ ↦ ⟨hζ.1, hε1U (hL'ε1 hζ.2)⟩
  have hLRU : L ⊆ R ∩ U := fun ζ hζ ↦ hL'RU (htL' (hLt hζ))
  have htU : UniqueDiffOn ℝ t := hRu.inter isOpen_ball
  have ht_eq : t = (R ∩ U) ∩ ball ζ0 ρ1 := by
    ext ζ
    exact ⟨fun h ↦ ⟨⟨h.1, hε1U (ball_subset_ball (half_le_self hε1.le) h.2)⟩, h.2⟩,
      fun h ↦ ⟨h.1.1, h.2⟩⟩
  -- The chart jets on `L`, within `t`.
  have hconv : ∀ i, TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ i (extChartAt I y ∘ G m) t)
      (iteratedFDerivWithin ℝ i (extChartAt I y ∘ G₀) t) atTop L := by
    intro i
    have h := hjets L hLc hLRU y (fun ζ hζ ↦ hL'src ζ (htL' (hLt hζ))) i
    have heq : ∀ (f : ℂ → E) (ζ : ℂ), ζ ∈ L →
        iteratedFDerivWithin ℝ i f t ζ = iteratedFDerivWithin ℝ i f (R ∩ U) ζ :=
      fun f ζ hζ ↦ by rw [ht_eq, iteratedFDerivWithin_inter_open isOpen_ball (hLt hζ).2]
    exact (h.congr (Eventually.of_forall fun m ζ hζ ↦ (heq _ ζ hζ).symm)).congr_right
      fun ζ hζ ↦ (heq _ ζ hζ).symm
  -- Smoothness of the chart compositions on `t`.
  have hG₀L' : ContinuousOn G₀ L' := hG₀.continuousOn.mono hL'RU
  have hsmooth : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (extChartAt I y ∘ G m) t := by
    filter_upwards [hGs L' hL'c hL'RU,
      eventually_mapsTo_of_tendstoUniformlyOn hL'c hG₀L' (hC0 L' hL'c hL'RU)
        (isOpen_extChartAt_source y) hL'src] with m hm hmaps
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (extChartAt I y ∘ G m) t :=
      (contMDiffOn_extChartAt (x := y)).comp (hm.mono htL')
        (fun ζ hζ ↦ by rw [← extChartAt_source (I := I)]; exact hmaps (htL' hζ))
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hsmooth0 : ContDiffOn ℝ ∞ (extChartAt I y ∘ G₀) t := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (extChartAt I y ∘ G₀) t :=
      (contMDiffOn_extChartAt (x := y)).comp (hG₀.mono (htL'.trans hL'RU))
        (fun ζ hζ ↦ by rw [← extChartAt_source (I := I)]; exact hL'src ζ (htL' hζ))
    exact contMDiffOn_iff_contDiffOn.1 h1
  -- The product window of parameters and source points.
  obtain ⟨r0, hr0, hr0W, hr0Φ⟩ : ∃ r0 > 0, ball p r0 ×ˢ ball x0 r0 ⊆ W ∧
      ∀ q' ∈ ball p r0, ∀ z ∈ S ∩ ball x0 r0, Φ (q', z) ∈ ball ζ0 (ρ1 / 2) := by
    have hcont : ContinuousWithinAt Φ (W ∩ univ ×ˢ S) (p, x0) := hΦ.continuousOn _ hx0W
    have hev := hcont.preimage_mem_nhdsWithin (ball_mem_nhds ζ0 (half_pos hρ1))
    obtain ⟨N, hNo, hNx, hNsub⟩ := mem_nhdsWithin.1 hev
    have hWN : W ∩ N ∈ 𝓝 (p, x0) := inter_mem (hW.mem_nhds hx0W.1) (hNo.mem_nhds hNx)
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hWN
    rw [← ball_prod_same] at hrsub
    refine ⟨r, hr, fun pz hpz ↦ (hrsub hpz).1, fun q' hq' z hz ↦ ?_⟩
    have hmem : (q', z) ∈ ball p r ×ˢ ball x0 r := ⟨hq', hz.2⟩
    exact hNsub ⟨(hrsub hmem).2, (hrsub hmem).1, mem_univ _, hz.1⟩
  set Ω : Set P := ball p r0 with hΩdef
  set s : Set ℂ := S ∩ ball x0 r0 with hsdef
  have hsU : UniqueDiffOn ℝ s := hSu.inter isOpen_ball
  have hΩs : Ω ×ˢ s ⊆ W ∩ univ ×ˢ S := fun pz hpz ↦
    ⟨hr0W ⟨hpz.1, hpz.2.2⟩, mem_univ _, hpz.2.1⟩
  have hΦt : MapsTo Φ (Ω ×ˢ s) t := fun pz hpz ↦
    ⟨hΦR (hΩs hpz), ball_subset_ball (half_le_self hρ1.le) (hr0Φ pz.1 hpz.1 pz.2 hpz.2)⟩
  set K0 := K ∩ closedBall x0 (r0 / 2) with hK0def
  have hK0 : IsCompact K0 := hK.inter_right isClosed_closedBall
  have hK0s : K0 ⊆ s := fun x hx ↦
    ⟨hKS hx.1, closedBall_subset_ball (half_lt_self hr0) hx.2⟩
  have hΦL : ∀ q' ∈ Ω, ∀ x ∈ K0, Φ (q', x) ∈ L := fun q' hq' x hx ↦
    ⟨hΦR (hΩs ⟨hq', hK0s hx⟩), ball_subset_closedBall (hr0Φ q' hq' x (hK0s hx))⟩
  have hmain := tendstoUniformlyOn_iteratedFDerivWithin_comp_moving
    (f := fun m ↦ extChartAt I y ∘ G m) (f₀ := extChartAt I y ∘ G₀) isOpen_ball hK0 hK0s hsU
    htU (hΦ.mono hΩs) hΦt hΦL hq (mem_ball_self hr0) hsmooth hsmooth0 hconv k
  -- Transfer to the read maps.
  refine ⟨K0, inter_mem_nhdsWithin K (closedBall_mem_nhds x0 (half_pos hr0)), ?_⟩
  filter_upwards [hmain V hV, hid (‖x0‖ + r0 + 1)] with m hm hidm x hx
  have hxs := hK0s hx
  have hSs : ∀ f : ℂ → E, iteratedFDerivWithin ℝ k f S x = iteratedFDerivWithin ℝ k f s x :=
    fun f ↦ by rw [hsdef, iteratedFDerivWithin_inter_open isOpen_ball hxs.2]
  have e1 : iteratedFDerivWithin ℝ k (extChartAt I y ∘ F₀) s x =
      iteratedFDerivWithin ℝ k (fun x ↦ (extChartAt I y ∘ G₀) (Φ (p, x))) s x := by
    refine iteratedFDerivWithin_congr (fun x' hx' ↦ ?_) hxs k
    have hpW : (p, x') ∈ W := hr0W ⟨mem_ball_self hr0, hx'.2⟩
    simp only [Function.comp_apply, htgt x' hx'.1 hpW]
  have e2 : iteratedFDerivWithin ℝ k (extChartAt I y ∘ F m) s x =
      iteratedFDerivWithin ℝ k (fun x ↦ (extChartAt I y ∘ G m) (Φ (q m, x))) s x := by
    refine iteratedFDerivWithin_congr (fun x' hx' ↦ ?_) hxs k
    have hR' : ‖x'‖ < ‖x0‖ + r0 + 1 := by
      have h1 := mem_ball.1 hx'.2
      have h2 := norm_le_insert' x' x0
      rw [← dist_eq_norm] at h2
      linarith
    simp only [Function.comp_apply, hidm x' hx'.1 hR']
  rw [hSs, hSs, e1, e2]
  exact hm x hx

/-- **(T, values) Uniform convergence through a moving reading**, on a compact manifold with
`TwoPointCharts`, under the hypotheses of `tendstoUniformlyOn_jets_moving_read`. -/
theorem tendstoUniformlyOn_moving_read [CompactSpace M] (hTP : TwoPointCharts I M)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : ℕ → ℂ → M) (G₀ : ℂ → M) {R U : Set ℂ} (hR : IsClosed R) (hRu : UniqueDiffOn ℝ R)
    (hU : IsOpen U) (hG₀ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ G₀ (R ∩ U))
    (hGs : ∀ K : Set ℂ, IsCompact K → K ⊆ R ∩ U →
      ∀ᶠ m in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (G m) K)
    (hC0 : ∀ K : Set ℂ, IsCompact K → K ⊆ R ∩ U → TendstoUniformlyOn G G₀ atTop K)
    (hjets : ∀ K : Set ℂ, IsCompact K → K ⊆ R ∩ U → ∀ y : M,
      (∀ ζ ∈ K, G₀ ζ ∈ (extChartAt I y).source) → ∀ k : ℕ,
      TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ G m) (R ∩ U))
        (iteratedFDerivWithin ℝ k (extChartAt I y ∘ G₀) (R ∩ U)) atTop K)
    (Φ : P × ℂ → ℂ) {W : Set (P × ℂ)} (hW : IsOpen W) {S : Set ℂ} (hSu : UniqueDiffOn ℝ S)
    (hΦ : ContDiffOn ℝ ∞ Φ (W ∩ univ ×ˢ S)) (hΦR : MapsTo Φ (W ∩ univ ×ˢ S) R)
    {q : ℕ → P} {p : P} (hq : Tendsto q atTop (𝓝 p))
    (F : ℕ → ℂ → M) (F₀ : ℂ → M)
    (hid : ∀ ρ : ℝ, ∀ᶠ m in atTop, ∀ z ∈ S, ‖z‖ < ρ → F m z = G m (Φ (q m, z)))
    (htgt : ∀ z ∈ S, (p, z) ∈ W → F₀ z = G₀ (Φ (p, z)))
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S) (hKW : ∀ z ∈ K, (p, z) ∈ W)
    (hKU : ∀ z ∈ K, Φ (p, z) ∈ U) :
    TendstoUniformlyOn F F₀ atTop K := by
  set A : Set ℂ := {z | z ∈ S ∧ (p, z) ∈ W ∧ Φ (p, z) ∈ U} with hAdef
  have hslice : ContinuousOn (fun z ↦ Φ (p, z)) A := by
    have h : ContinuousOn Φ (W ∩ univ ×ˢ S) := hΦ.continuousOn
    exact h.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦
      ⟨hz.2.1, mem_univ _, hz.1⟩
  have hF₀ : ContinuousOn F₀ A := by
    have h : ContinuousOn (fun z ↦ G₀ (Φ (p, z))) A :=
      hG₀.continuousOn.comp hslice fun z hz ↦ ⟨hΦR ⟨hz.2.1, mem_univ _, hz.1⟩, hz.2.2⟩
    exact h.congr fun z hz ↦ htgt z hz.1 hz.2.1
  refine tendstoUniformlyOn_of_chartwise hTP hF₀ (fun K' hK'A hK' y hy ↦ ?_) hK
    (fun z hz ↦ ⟨hKS hz, hKW z hz, hKU z hz⟩)
  have h0 := tendstoUniformlyOn_jets_moving_read G G₀ hR hRu hU hG₀ hGs hC0 hjets Φ hW hSu hΦ
    hΦR hq F F₀ hid htgt hK' (fun z hz ↦ (hK'A hz).1) (fun z hz ↦ (hK'A hz).2.1)
    (fun z hz ↦ (hK'A hz).2.2) y hy 0
  exact DiscVertexMapClauses.tendstoUniformlyOn_of_iteratedFDerivWithin_zero h0

end JainFirst.Unconditional.DiscNativeConvergence
