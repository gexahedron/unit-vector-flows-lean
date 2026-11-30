module

public import JainFirst.Unconditional.Polygon.Recover.PolygonEndRate
public import JainFirst.Unconditional.Polygon.Recover.ValueField
public import JainFirst.Unconditional.Polygon.Centre.SelectedCentre
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
public import JainFirst.NativeInterface.V2.AffineEndDifferential
public import JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
import all JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.PerturbationConditions

/-!
# End decay of the recovered value field (package R2, step (2c))

Source: Robbin–Salamon 2001, Theorems A–B (a finite-energy holomorphic half-strip converging to a
nondegenerate chord converges exponentially, with its first derivatives, at every rate below the
spectral gap); McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §3.1–3.3 (the
inverse exponential reading `ξ = Q(·, incl f - incl u)` of a nearby map is a smooth function of the
difference with `Q(·, 0) = 0`, so its first jet is bounded by the first jet of the difference);
Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8i (weights below the gap).

For the selected native local model `M` at a centre `u` on `d₀`:

* `SelectedEndRate G φ a X d i m₀ w κ`: in every chart `ψ` centred at `m₀`, the straightened end map
  `chordFlowRawEnd B_i (w ∘ e_i)` of `w` on the end `i` of `d` has `C¹` size `≤ C e^{-κ|s|}`.
* `exists_selectedEndRate`: one `γ > δ⋆` such that every native polygon of every seed satisfies
  `SelectedEndRate` at every `κ < γ` on every end (from `exists_selectedPolygonEnd_rate`).
* `selectedEndRate_transport`: the rate passes to the transported map `w ∘ τ_p` of a map on the
  moving domain `(Src).domain p` (`selectedEnd_transport_eq`; the end strip data do not depend on
  the seed).
* `exists_valueField_end`: the value field of `exists_valueField`, now with the smoothness of the
  reading `Q` retained, and **end decay**: if `u` and a nearby map `f` both satisfy `SelectedEndRate`
  at `κ` on the end `i`, then the first jet of `v = Q(features, incl f - incl u)` in the end
  coordinates, `(v ∘ e_i, ∂_s (v ∘ e_i), ∂_t (v ∘ e_i))`, is `≤ C e^{-κ|s|}` far on that end. Inputs:
  Lipschitz/`C¹` bounds of the chord flow in the chart (`exists_flowDifference_firstJet_bound`), of
  `Q` (`Analysis.exists_fiberDifference_comp_firstJet_bound`), and the bounded feature jet `M.j`
  (cylindrical frame of the harmonic ends: `chart_fderivWithin_apply`, `firstSourceVector_on_chart`).
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Capping

local notation "Point" => (ℝ × ℝ)

/-! ### A generic first-jet bound for differences of two curves through a smooth family -/

theorem uniqueDiffOn_closedStrip' : UniqueDiffOn ℝ (closedStrip : Set Point) := by
  rw [← prod_univ_Icc_eq_closedStrip]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

/-- **Two curves through a smooth family.** If `Φ(t, w)` is smooth for `w` in a ball, then for two
small `C¹` maps `a₁, a₂` on a subset of the closed strip the difference `Φ(t, a₁) - Φ(t, a₂)` has
first jet bounded by the first jets of `a₁` and `a₂`. -/
theorem exists_flowDifference_firstJet_bound {F Y : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Φ : ℝ × F → Y) {ρ : ℝ} (hρ : 0 < ρ) (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ ball (0 : F) ρ))
    {r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (s : Set Point) (hs : UniqueDiffOn ℝ s)
    (hsS : s ⊆ closedStrip) (a₁ a₂ : Point → F) (h₁ : ContDiffOn ℝ 1 a₁ s)
    (h₂ : ContDiffOn ℝ 1 a₂ s) (hr₁ : ∀ q ∈ s, ‖a₁ q‖ ≤ r) (hr₂ : ∀ q ∈ s, ‖a₂ q‖ ≤ r) :
    ∃ C > (0 : ℝ), ∀ q ∈ s,
      ‖Φ (q.2, a₁ q) - Φ (q.2, a₂ q)‖ +
        ‖fderivWithin ℝ (fun y ↦ Φ (y.2, a₁ y) - Φ (y.2, a₂ y)) s q‖ ≤
          C * ((‖a₁ q‖ + ‖fderivWithin ℝ a₁ s q‖) + (‖a₂ q‖ + ‖fderivWithin ℝ a₂ s q‖)) := by
  have hsnd : ContDiffOn ℝ 1 (Prod.snd : Point → ℝ) s := contDiff_snd.contDiffOn
  have hmaps : MapsTo (Prod.snd : Point → ℝ) s (Icc 0 1) := fun q hq ↦ (hsS hq)
  have hDsnd : ∀ q ∈ s, ‖fderivWithin ℝ (Prod.snd : Point → ℝ) s q‖ ≤ 1 := by
    intro q hq
    rw [fderivWithin_snd (hs q hq)]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  obtain ⟨C₁, hC₁, hb₁⟩ := Analysis.exists_fiberDifference_comp_firstJet_bound Φ univ isOpen_univ
    hρ hΦ (Icc 0 1) isCompact_Icc (subset_univ _) hr hrρ zero_le_one s hs Prod.snd a₁ hsnd h₁
    hmaps hr₁ hDsnd
  obtain ⟨C₂, hC₂, hb₂⟩ := Analysis.exists_fiberDifference_comp_firstJet_bound Φ univ isOpen_univ
    hρ hΦ (Icc 0 1) isCompact_Icc (subset_univ _) hr hrρ zero_le_one s hs Prod.snd a₂ hsnd h₂
    hmaps hr₂ hDsnd
  set P₁ : Point → Y := fun y ↦ Φ (y.2, a₁ y) - Φ (y.2, 0) with hP₁
  set P₂ : Point → Y := fun y ↦ Φ (y.2, a₂ y) - Φ (y.2, 0) with hP₂
  have hsmooth : ∀ a : Point → F, ContDiffOn ℝ 1 a s → (∀ q ∈ s, ‖a q‖ ≤ r) →
      ContDiffOn ℝ 1 (fun y ↦ Φ (y.2, a y) - Φ (y.2, 0)) s := by
    intro a ha har
    have hΦ1 : ContDiffOn ℝ 1 Φ (univ ×ˢ ball (0 : F) ρ) := hΦ.of_le (by simp)
    refine (hΦ1.comp (hsnd.prodMk ha) fun q hq ↦ ⟨mem_univ _, mem_ball_zero_iff.2
      ((har q hq).trans_lt hrρ)⟩).sub
      (hΦ1.comp (hsnd.prodMk contDiffOn_const) fun q _ ↦ ⟨mem_univ _, mem_ball_self hρ⟩)
  have hd₁ := hsmooth a₁ h₁ hr₁
  have hd₂ := hsmooth a₂ h₂ hr₂
  refine ⟨2 * (C₁ + C₂), by positivity, fun q hq ↦ ?_⟩
  have hfun : (fun y ↦ Φ (y.2, a₁ y) - Φ (y.2, a₂ y)) = fun y ↦ P₁ y - P₂ y := by
    funext y
    simp only [P₁, P₂]
    abel
  have hD : fderivWithin ℝ (fun y ↦ Φ (y.2, a₁ y) - Φ (y.2, a₂ y)) s q =
      fderivWithin ℝ P₁ s q - fderivWithin ℝ P₂ s q := by
    rw [hfun]
    exact fderivWithin_sub (hs q hq) (hd₁.differentiableOn one_ne_zero q hq)
      (hd₂.differentiableOn one_ne_zero q hq)
  have hval : Φ (q.2, a₁ q) - Φ (q.2, a₂ q) = P₁ q - P₂ q := by
    simp only [P₁, P₂]
    abel
  rw [hD, hval]
  have hds : ‖((1, 0) : Point)‖ ≤ 1 := by simp
  have hdt : ‖((0, 1) : Point)‖ ≤ 1 := by simp
  have e₁s := hb₁ q hq (1, 0) hds
  have e₁t := hb₁ q hq (0, 1) hdt
  have e₂s := hb₂ q hq (1, 0) hds
  have e₂t := hb₂ q hq (0, 1) hdt
  have hop := Native.StripAnalysis.norm_plane_linearMap_le_directions
    (fderivWithin ℝ P₁ s q - fderivWithin ℝ P₂ s q)
  simp only [sub_apply] at hop
  have n₁ := norm_sub_le (P₁ q) (P₂ q)
  have n₂ := norm_sub_le (fderivWithin ℝ P₁ s q (1, 0)) (fderivWithin ℝ P₂ s q (1, 0))
  have n₃ := norm_sub_le (fderivWithin ℝ P₁ s q (0, 1)) (fderivWithin ℝ P₂ s q (0, 1))
  have hJ₁ : 0 ≤ ‖a₁ q‖ + ‖fderivWithin ℝ a₁ s q‖ := by positivity
  have hJ₂ : 0 ≤ ‖a₂ q‖ + ‖fderivWithin ℝ a₂ s q‖ := by positivity
  have k₁ : C₁ * (‖a₁ q‖ + ‖fderivWithin ℝ a₁ s q‖) ≤
      (C₁ + C₂) * (‖a₁ q‖ + ‖fderivWithin ℝ a₁ s q‖) :=
    mul_le_mul_of_nonneg_right (by linarith) hJ₁
  have k₂ : C₂ * (‖a₂ q‖ + ‖fderivWithin ℝ a₂ s q‖) ≤
      (C₁ + C₂) * (‖a₂ q‖ + ‖fderivWithin ℝ a₂ s q‖) :=
    mul_le_mul_of_nonneg_right (by linarith) hJ₂
  nlinarith [norm_nonneg (P₁ q), norm_nonneg (P₂ q),
    norm_nonneg (fderivWithin ℝ P₁ s q (1, 0)), norm_nonneg (fderivWithin ℝ P₂ s q (1, 0)),
    norm_nonneg (fderivWithin ℝ P₁ s q (0, 1)), norm_nonneg (fderivWithin ℝ P₂ s q (0, 1))]

/-! ### End rates of the selected geometry -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Label" => Option V2.Label
local notation "L" Y => V2.decoratedLabels G Y
local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "δ⋆" => selectedWeight G φ
local notation "incl" => sphereProductInclusion (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)

/-- **The `C¹` end rate of a map on one end of a selected polygon domain**, in every chart
centred at `m₀`. -/
@[expose] def SelectedEndRate (a : Λ) {n : ℕ} (X : Fin (n + 1) → Label) (d : PolygonDomain n)
    (i : Fin (n + 1)) (m₀ : Mₛ) (w : ℂ → Mₛ) (κ : ℝ) : Prop :=
  ∀ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞, m₀ ∈ ψ.source → ψ m₀ = 0 →
    ∃ C > (0 : ℝ), ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
          (w ∘ (((selectedGeometry G φ a).polygonData n X d).endChart i).toFun) (s, t) ∈
        ψ.source ∧
      ‖ψ (chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
          (w ∘ (((selectedGeometry G φ a).polygonData n X d).endChart i).toFun) (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
          (w ∘ (((selectedGeometry G φ a).polygonData n X d).endChart i).toFun))
          closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|)

/-- The chord at an end of a native polygon with prescribed chords. -/
theorem exists_endPaths_chord (a : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))) (i : Fin (n + 1)) :
    ∃ g : HamiltonianChord ((selectedGeometry G φ a).stripDataAtEnd X i)
        (L (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i))
        (L (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i)),
      (selectedGeometry G φ a).endPaths X x z i = g.val := by
  cases i using Fin.cases with
  | zero => exact ⟨z, rfl⟩
  | succ j => exact ⟨x j, rfl⟩

/-- **One rate `γ > δ⋆` for all native polygons** (`exists_selectedPolygonEnd_rate`). -/
theorem exists_selectedEndRate :
    ∃ γ : ℝ, δ⋆ < γ ∧ ∀ (a : Λ) {n : ℕ} (_ : 2 ≤ n) (X : Fin (n + 1) → Label)
      (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
      (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))) (d : PolygonDomain n)
      (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
        ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))
      (i : Fin (n + 1)) (κ : ℝ), 0 < κ → κ < γ →
        SelectedEndRate G φ a X d i ((selectedGeometry G φ a).endPaths X x z i chordStart) u.toFun κ := by
  obtain ⟨γ, hδγ, hγ⟩ := exists_selectedPolygonEnd_rate G φ
  refine ⟨γ, hδγ, ?_⟩
  intro a n hn X x z d u i κ hκ hκγ ψ hψ h0
  obtain ⟨g, hg⟩ := exists_endPaths_chord G φ a X x z i
  rw [hg] at hψ h0
  exact hγ a hn X d u i g hg ψ hψ h0 κ hκ hκγ

/-- The end strip data of the selected geometry do not depend on the seed. -/
theorem selectedGeometry_stripDataAtEnd_seed (a a' : Λ) {n : ℕ} (X : Fin (n + 1) → Label) :
    (selectedGeometry G φ a).stripDataAtEnd X = (selectedGeometry G φ a').stripDataAtEnd X := by
  unfold JainFirst.Floer.FloerGeometry.stripDataAtEnd
  rw [selectedGeometry_pairData, selectedGeometry_pairData]

/-- The end charts of the selected geometry do not depend on the seed. -/
theorem selectedGeometry_endChart_seed (a a' : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (d : PolygonDomain n) (i : Fin (n + 1)) :
    ((selectedGeometry G φ a).polygonData n X d).endChart i =
      ((selectedGeometry G φ a').polygonData n X d).endChart i := by
  rw [selectedGeometry_eq, selectedGeometry_eq, blockSeedParameterGeometry,
    blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart,
    blockSeedFamilyFloerGeometry_chart]

private theorem eventually_signed_pos {n' : ℕ} (i : Fin (n' + 1)) :
    ∀ᶠ s : ℝ in endFilter (decide (i = 0)), 0 < (if i = 0 then -s else s) := by
  by_cases hi : i = 0
  · simp only [endFilter, hi, decide_true, ite_true]
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
    linarith
  · simp only [endFilter, hi, decide_false, Bool.false_eq_true, ite_false]
    exact eventually_gt_atTop 0

/-- **Transport of the end rate**: the rate of a map `w` on the moving domain
`(Src).domain p = d` (seed `a'`) gives the rate of `w ∘ τ_p` on the reference domain `d₀`
(seed `a`). -/
theorem selectedEndRate_transport (a a' : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (d₀ : NormalizedDomain n) (p : Fin (n - 2) → ℝ) {d : PolygonDomain n}
    (hd : (harmonicNormalizedSource hn d₀).domain p = d) (i : Fin (n + 1)) (m₀ : Mₛ)
    (w : ℂ → Mₛ) {κ : ℝ} (h : SelectedEndRate G φ a' X d i m₀ w κ) :
    SelectedEndRate G φ a X d₀.val i m₀ (w ∘ (harmonicNormalizedSource hn d₀).discTransport p) κ := by
  subst hd
  intro ψ hψ h0
  obtain ⟨C, hC, hev⟩ := h ψ hψ h0
  refine ⟨C, hC, ?_⟩
  have hB := selectedGeometry_stripDataAtEnd_seed G φ a' a X
  have hE := selectedGeometry_endChart_seed G φ a' a X ((harmonicNormalizedSource hn d₀).domain p) i
  filter_upwards [hev, eventually_signed_pos i] with s hs hpos t ht
  set F₁ := chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
    ((w ∘ (harmonicNormalizedSource hn d₀).discTransport p) ∘
      (((selectedGeometry G φ a).polygonData n X d₀.val).endChart i).toFun) with hF₁
  set F₂ := chordFlowRawEnd ((selectedGeometry G φ a').stripDataAtEnd X i)
    (w ∘ (((selectedGeometry G φ a').polygonData n X
      ((harmonicNormalizedSource hn d₀).domain p)).endChart i).toFun) with hF₂
  have heq : EqOn F₁ F₂ (endHalfStrip (decide (i = 0))) := by
    intro q hq
    rw [hF₁, hF₂, selectedEnd_transport_eq G φ a hn X d₀ p i w hq, hB, hE]
  have hlen : 0 < PolygonEndLocalization.signedEndLength i (s, t) := by
    unfold PolygonEndLocalization.signedEndLength
    exact hpos
  have hnear : endHalfStrip (decide (i = 0)) ∈ 𝓝[closedStrip] (s, t) := by
    have hO : {q : Point | 0 < PolygonEndLocalization.signedEndLength i q} ∈ 𝓝 (s, t) :=
      (isOpen_lt continuous_const (PolygonEndLocalization.continuous_signedEndLength i)).mem_nhds hlen
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with q h1 h2
    exact (PolygonEndLocalization.mem_endHalfStrip_iff_signedEndLength i).2 ⟨h1.le, h2⟩
  have hst : (s, t) ∈ endHalfStrip (decide (i = 0)) :=
    (PolygonEndLocalization.mem_endHalfStrip_iff_signedEndLength i).2 ⟨hlen.le, ht⟩
  have hev' : (ψ ∘ F₁) =ᶠ[𝓝[closedStrip] (s, t)] (ψ ∘ F₂) := by
    filter_upwards [hnear] with q hq
    simp only [Function.comp_apply, heq hq]
  have hpt : F₁ (s, t) = F₂ (s, t) := heq hst
  rw [hpt, hev'.fderivWithin_eq (by simp only [Function.comp_apply, hpt])]
  exact hs t ht

/-! ### The value field with its smooth reading, and its end decay -/

section Model

variable {G φ}

local instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Features" => ((Fin (n + 1) → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ))
local notation "α" => (graphPolygonRotationParameters (ι := Fin (n + 1)) (E := E))

/-- **The value field with its smooth inverse reading retained** (the construction of
`exists_valueField`, exporting the reading `Q`: smooth on `U ×ˢ ball 0 ρ`, `U ⊇ range α`,
`Q(α q, 0) = 0`). -/
theorem exists_valueField_data (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ ρ > (0 : ℝ), ∃ U : Set Features, IsOpen U ∧ ∃ Q : Features × Ambient → Fibre,
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ) ∧ range α ⊆ U ∧ (∀ q, Q (α q, 0) = 0) ∧
      ∃ ε > (0 : ℝ), ε ≤ ρ / 2 ∧
      ∀ f : ℂ → Mₛ, ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ f d₀.val.surface →
        (∀ y ∈ d₀.val.surface, ‖incl (f y) - incl (u.toFun y)‖ < ε) →
        ContDiffOn ℝ ∞ (fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y)))
            d₀.val.surface ∧
          (∀ y ∈ d₀.val.surface,
            Q (M.A.features y, incl (f y) - incl (u.toFun y)) ∈ ball 0 M.T.radius ∧
            M.T.tube (y, Q (M.A.features y, incl (f y) - incl (u.toFun y))) = f y) ∧
          ∀ i : Fin (n + 1), ∀ y ∈ d₀.val.side i,
            f y ∈ V2.decoratedLabels G (FloerGeometry.sideLabels X i) →
            Q (M.A.features y, incl (f y) - incl (u.toFun y)) ∈
              GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide i y := by
  classical
  obtain ⟨r, Cr, hr, -, hInj, e, he, -⟩ :=
    M.A.exists_tube_radius G φ (FloerGeometry.sideLabels X)
  set r₀ := min r M.T.radius with hr₀def
  have hr₀ : 0 < r₀ := lt_min hr M.T.radius_pos
  obtain ⟨ρ, U, Q, hρ, hU, hRange, hQ, hZero, hRec⟩ :=
    exists_graphPolygonRotatedTube_recovery G φ (FloerGeometry.sideLabels X) (u.toFun 0) hr₀
  have hRecA : ∀ w ∈ d₀.val.surface, ∀ y : Dart E → UnitSphere, ‖incl y - incl (u.toFun w)‖ < ρ →
      Q (M.A.features w, incl y - incl (u.toFun w)) ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r₀ ∧
        M.A.tube G φ (FloerGeometry.sideLabels X)
          (w, Q (M.A.features w, incl y - incl (u.toFun w))) = y := by
    intro w hw y hy
    have h := hRec (M.A.parameters w) y
    rw [show graphPolygonRotatedTube G φ (FloerGeometry.sideLabels X) (u.toFun 0)
        (M.A.parameters w) 0 = u.toFun w from M.A.tube_zero G φ (FloerGeometry.sideLabels X) hw] at h
    exact h hy
  have hRangeA : range M.A.features ⊆ U := M.A.features_range_subset.trans hRange
  have hZeroA : ∀ w, Q (M.A.features w, 0) = 0 := fun w ↦ hZero (M.A.parameters w)
  have hVert : ∀ w v, v ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r → Injective
      (mfderiv 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) Iₛ
        (fun a ↦ M.A.tube G φ (FloerGeometry.sideLabels X) (w, a)) v) := by
    intro w v hv
    rw [← he w v hv]
    exact (e w v hv).injective
  obtain ⟨εb, hεb, hεbρ, hBdry⟩ := GraphPolygonReferenceField.exists_tube_recovery_boundary_radius
    G φ (FloerGeometry.sideLabels X) M.A u.onSide hρ hInj hVert Q hRangeA hQ.continuousOn hZeroA
    (fun w hw y hy ↦ ⟨(ball_subset_ball (min_le_left _ _)) (hRecA w hw y hy).1,
      (hRecA w hw y hy).2⟩)
  refine ⟨ρ, hρ, U, hU, Q, hQ, hRange, hZero, min εb (ρ / 2), lt_min hεb (half_pos hρ),
    min_le_right _ _, ?_⟩
  intro f hf hclose
  have hcloseρ : ∀ y ∈ d₀.val.surface, ‖incl (f y) - incl (u.toFun y)‖ < ρ :=
    fun y hy ↦ (hclose y hy).trans_le ((min_le_left _ _).trans hεbρ)
  have hfi : ContDiffOn ℝ ∞ (fun y ↦ incl (f y)) d₀.val.surface :=
    contMDiffOn_iff_contDiffOn.1 ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn hf)
  have hui : ContDiffOn ℝ ∞ (fun y ↦ incl (u.toFun y)) d₀.val.surface :=
    contMDiffOn_iff_contDiffOn.1
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn u.smooth)
  refine ⟨?_, ?_, ?_⟩
  · exact hQ.comp (M.A.contDiffOn_features.prodMk (hfi.sub hui))
      (fun y hy ↦ ⟨hRangeA ⟨y, rfl⟩, mem_ball_zero_iff.2 (hcloseρ y hy)⟩)
  · intro y hy
    obtain ⟨h1, h2⟩ := hRecA y hy (f y) (hcloseρ y hy)
    refine ⟨(ball_subset_ball (min_le_right _ _)) h1, ?_⟩
    rw [M.tube_eq]
    exact h2
  · intro i y hy hfy
    have hsupp : f y ∈ (graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).support := by
      rw [graphBranes_support]
      exact hfy
    have hys : y ∈ d₀.val.surface := d₀.val.side_subset_surface i hy
    exact hBdry i y hy (f y) hsupp ((hclose y hys).trans_le (min_le_left _ _))

set_option quotPrecheck false in
local notation "e" i:max => (((selectedGeometry G φ a).polygonData n X d₀.val).endChart i).toFun
set_option quotPrecheck false in
local notation "Deep" i:max R:max =>
  (closedStrip ∩ {q : Point | R < PolygonEndLocalization.signedEndLength i q})

/-- The end charts of the selected geometry are the harmonic affine charts on the closed strip. -/
theorem selected_endChart_eq_harmonic (a' : Λ) (d : PolygonDomain n) (i : Fin (n + 1))
    {q : Point} (hq : q ∈ closedStrip) :
    (((selectedGeometry G φ a').polygonData n X d).endChart i).toFun q =
      ((harmonicAffineEndRadii d hn).chart i).toFun q := by
  have hChart : ((selectedGeometry G φ a').polygonData n X d).endChart i =
      ((blockFloerGeometry (selectedPair G φ) (J₀) (Native.Slice.Block.productStructure_compatible
        (Dart E)) (selectedDegree G φ)).polygonData n X d).endChart i := by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  rw [hChart]
  exact blockFloerGeometry_chart d hn (selectedPair G φ) X (J₀)
    (Native.Slice.Block.productStructure_compatible (Dart E)) (selectedDegree G φ) i hq

theorem deep_subset_endHalfStrip (i : Fin (n + 1)) {R' : ℝ} (hR' : 0 ≤ R') :
    Deep i R' ⊆ endHalfStrip (decide (i = 0)) := fun _ hq ↦
  (PolygonEndLocalization.mem_endHalfStrip_iff_signedEndLength i).2 ⟨hR'.trans hq.2.le, hq.1⟩

theorem isOpen_deepLength (i : Fin (n + 1)) (R' : ℝ) :
    IsOpen {q : Point | R' < PolygonEndLocalization.signedEndLength i q} :=
  isOpen_lt continuous_const (PolygonEndLocalization.continuous_signedEndLength i)

/-- **Bounded derivative of the features in the end coordinates** (cylindrical frame of the
harmonic ends: the feature first jet `M.j` is bounded). -/
theorem norm_fderivWithin_features_end_le (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) {R' : ℝ} (hR' : 0 ≤ R') {y : Point} (hy : y ∈ Deep i R') :
    ‖fderivWithin ℝ (M.A.features ∘ (e i)) (Deep i R') y‖ ≤ 2 * ‖M.j‖ := by
  set T := endHalfStrip (decide (i = 0)) with hT
  set Rh := harmonicAffineEndRadii d₀.val hn with hRh
  have hyT : y ∈ T := deep_subset_endHalfStrip i hR' hy
  have hsT : (Deep i R') =ᶠ[𝓝 y] T := by
    filter_upwards [(isOpen_deepLength i R').mem_nhds hy.2] with q hq
    constructor
    · intro h
      exact (PolygonEndLocalization.mem_endHalfStrip_iff_signedEndLength i).2
        ⟨hR'.trans hq.le, h.1⟩
    · intro h
      exact ⟨((PolygonEndLocalization.mem_endHalfStrip_iff_signedEndLength i).1 h).2, hq⟩
  have hEq : EqOn (e i) (Rh.chart i).toFun T := fun q hq ↦
    selected_endChart_eq_harmonic (G := G) (φ := φ) (hn := hn) a d₀.val i hq.2
  have hsurf : (e i) y ∈ d₀.val.surface :=
    (((selectedGeometry G φ a).polygonData n X d₀.val).endChart i).mapsTo_surface hyT
  have hfd : DifferentiableWithinAt ℝ M.A.features d₀.val.surface ((e i) y) :=
    (M.A.contDiffOn_features.differentiableOn (by simp)) _ hsurf
  have hed : DifferentiableWithinAt ℝ (e i) (Deep i R') y :=
    ((((selectedGeometry G φ a).polygonData n X d₀.val).endChart i).smooth.differentiableOn
      (by simp) y hyT).mono (deep_subset_endHalfStrip i hR')
  have hmaps : MapsTo (e i) (Deep i R') d₀.val.surface := fun q hq ↦
    (((selectedGeometry G φ a).polygonData n X d₀.val).endChart i).mapsTo_surface
      (deep_subset_endHalfStrip i hR' hq)
  have hU : UniqueDiffWithinAt ℝ (Deep i R') y :=
    (uniqueDiffOn_closedStrip'.inter (isOpen_deepLength i R')) y hy
  rw [fderivWithin_comp y hfd hed hmaps hU]
  have hde : fderivWithin ℝ (e i) (Deep i R') y = fderivWithin ℝ (Rh.chart i).toFun T y := by
    rw [fderivWithin_congr_set hsT]
    exact fderivWithin_congr hEq (hEq hyT)
  rw [hde]
  have hfirst : (harmonicPolygonSobolevData d₀.val hn δ⋆).first ((e i) y) =
      Rh.cylindricalEndVector i ((Rh.chart i).toFun y) := by
    rw [hEq hyT]
    exact Rh.firstSourceVector_on_chart i hyT
  have hsecond : (harmonicPolygonSobolevData d₀.val hn δ⋆).second ((e i) y) =
      Complex.I * Rh.cylindricalEndVector i ((Rh.chart i).toFun y) := by
    change Complex.I * (harmonicPolygonSobolevData d₀.val hn δ⋆).first ((e i) y) = _
    rw [hfirst]
  have hjet := M.jet_eq ⟨(e i) y, hsurf⟩
  have hjb : ‖M.j ⟨(e i) y, hsurf⟩‖ ≤ ‖M.j‖ := M.j.norm_coe_le_norm _
  have h₁ : ‖((fderivWithin ℝ M.A.features d₀.val.surface ((e i) y)).comp
      (fderivWithin ℝ (Rh.chart i).toFun T y)) (1, 0)‖ ≤ ‖M.j‖ := by
    rw [ContinuousLinearMap.comp_apply, Rh.chart_fderivWithin_apply i hyT,
      Complex.equivRealProdCLM_symm_apply]
    have : ((((1, 0) : Point).1 : ℂ) + (((1, 0) : Point).2 : ℂ) * Complex.I) *
        Rh.cylindricalEndVector i ((Rh.chart i).toFun y) =
        (harmonicPolygonSobolevData d₀.val hn δ⋆).first ((e i) y) := by
      rw [hfirst]; simp
    rw [this]
    have h2 := congrArg (fun q ↦ q.2.1) hjet
    simp only [polygonFeatureFirstJet] at h2
    rw [← h2]
    exact (norm_fst_le (M.j ⟨(e i) y, hsurf⟩).2).trans ((norm_snd_le _).trans hjb)
  have h₂ : ‖((fderivWithin ℝ M.A.features d₀.val.surface ((e i) y)).comp
      (fderivWithin ℝ (Rh.chart i).toFun T y)) (0, 1)‖ ≤ ‖M.j‖ := by
    rw [ContinuousLinearMap.comp_apply, Rh.chart_fderivWithin_apply i hyT,
      Complex.equivRealProdCLM_symm_apply]
    have : ((((0, 1) : Point).1 : ℂ) + (((0, 1) : Point).2 : ℂ) * Complex.I) *
        Rh.cylindricalEndVector i ((Rh.chart i).toFun y) =
        (harmonicPolygonSobolevData d₀.val hn δ⋆).second ((e i) y) := by
      rw [hsecond]; simp
    rw [this]
    have h2 := congrArg (fun q ↦ q.2.2) hjet
    simp only [polygonFeatureFirstJet] at h2
    rw [← h2]
    exact (norm_snd_le (M.j ⟨(e i) y, hsurf⟩).2).trans ((norm_snd_le _).trans hjb)
  exact (Native.StripAnalysis.norm_plane_linearMap_le_directions _).trans (by linarith)

/-- A chart centred at the start of the chord at an end of a native polygon. -/
theorem exists_centredChart_endPath (a' : Λ)
    (x' : ∀ i : Fin n, (selectedGeometry G φ a').Generators (X i.castSucc) (X i.succ))
    (z' : (selectedGeometry G φ a').Generators (X 0) (X (Fin.last n))) (i : Fin (n + 1)) :
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞,
      (selectedGeometry G φ a').endPaths X x' z' i chordStart ∈ ψ.source ∧
      ψ ((selectedGeometry G φ a').endPaths X x' z' i chordStart) = 0 := by
  obtain ⟨g, hg⟩ := exists_endPaths_chord G φ a' X x' z' i
  have hB : (selectedGeometry G φ a').stripDataAtEnd X i =
      (selectedGeometry G φ a').pairData (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i)
        (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i) := by
    unfold JainFirst.Floer.FloerGeometry.stripDataAtEnd
    cases i using Fin.cases <;> rfl
  have hHam : ((selectedGeometry G φ a').stripDataAtEnd X i).hamiltonian =
      (roundGraphHeightPairData G φ (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i)
        (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i)).hamiltonian := by
    rw [hB, selectedGeometry_pairData]
    exact selectedPair_hamiltonian G φ _ _
  let gH : HamiltonianChord (I := Iₛ) (roundGraphHeightPairData G φ
      (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i)
      (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))
      (L (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i))
      (L (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i)) :=
    ⟨g.val, by rw [← hHam]; exact g.property⟩
  obtain ⟨ψ, hx, -, hzero, -⟩ := Centre.endModelWeight_selectedWeight G φ _ _ gH
  rw [hg]
  exact ⟨ψ, hx, hzero⟩

omit [Fintype E] in
theorem exists_deep_of_eventually_endFilter {n' : ℕ} (i : Fin (n' + 1)) {P : ℝ → Prop}
    (h : ∀ᶠ s in endFilter (decide (i = 0)), P s) :
    ∃ R : ℝ, ∀ q : Point, R < PolygonEndLocalization.signedEndLength i q → P q.1 := by
  by_cases hi : i = 0
  · simp only [endFilter, hi, decide_true, ite_true] at h
    obtain ⟨A, hA⟩ := eventually_atBot.1 h
    refine ⟨-A, fun q hq ↦ hA _ ?_⟩
    simp only [PolygonEndLocalization.signedEndLength, hi, ite_true] at hq
    linarith
  · simp only [endFilter, hi, decide_false, Bool.false_eq_true, ite_false] at h
    obtain ⟨A, hA⟩ := eventually_atTop.1 h
    refine ⟨A, fun q hq ↦ hA _ ?_⟩
    simp only [PolygonEndLocalization.signedEndLength, hi, ite_false] at hq
    linarith

omit [Fintype E] in
theorem signedEndLength_eq_abs {n' : ℕ} (i : Fin (n' + 1)) {q : Point}
    (hq : 0 ≤ PolygonEndLocalization.signedEndLength i q) :
    PolygonEndLocalization.signedEndLength i q = |q.1| := by
  unfold PolygonEndLocalization.signedEndLength at hq ⊢
  split_ifs at hq ⊢
  · rw [abs_of_nonpos (by linarith)]
  · rw [abs_of_nonneg hq]

private theorem compactSpace_rotations'' :
    CompactSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let eR := stiefelTwoHomeomorphSpecialOrthogonalGroup
  exact ⟨by simpa only [image_univ, eR.surjective.range_eq] using
    isCompact_univ.image eR.continuous⟩

/-- **(2c) End decay of the value field.** If the reference map `u` and a nearby map `f` both
have the end rate `κ` on the end `i` (in charts centred at the chord start), then the first jet of
the value field `v = Q(features, incl f - incl u)` in the end coordinates is `≤ C e^{-κ|s|}` far
on that end. -/
theorem valueField_end_decay (M : SelectedLocalModel G φ a hn X d₀ x z u)
    {ρ : ℝ} (hρ : 0 < ρ) {U : Set Features} (hU : IsOpen U) (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ)) (hKU : range α ⊆ U)
    (hZero : ∀ q, Q (α q, 0) = 0)
    {f : ℂ → Mₛ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ f d₀.val.surface)
    (hclose : ∀ y ∈ d₀.val.surface, ‖incl (f y) - incl (u.toFun y)‖ ≤ ρ / 2)
    (i : Fin (n + 1)) {κ : ℝ} (hκ : 0 < κ)
    (hu : SelectedEndRate G φ a X d₀.val i
      ((selectedGeometry G φ a).endPaths X x z i chordStart) u.toFun κ)
    (hfr : SelectedEndRate G φ a X d₀.val i
      ((selectedGeometry G φ a).endPaths X x z i chordStart) f κ) :
    ∃ C R₀ : ℝ, ∀ q ∈ endHalfStrip (decide (i = 0)), R₀ ≤ |q.1| →
      ‖((fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y))) ((e i) q),
        fderivWithin ℝ ((fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y))) ∘ (e i))
          closedStrip q (1, 0),
        fderivWithin ℝ ((fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y))) ∘ (e i))
          closedStrip q (0, 1))‖ ≤ C * Real.exp (-(κ * |q.1|)) := by
  classical
  have hform : (sphereProductForm (Dart E)).IsNondegenerate := (hσ).isNondegenerate
  set B := (selectedGeometry G φ a).stripDataAtEnd X i with hBdef
  set ec := ((selectedGeometry G φ a).polygonData n X d₀.val).endChart i with hec
  obtain ⟨ψ, hψs, hψ0⟩ := exists_centredChart_endPath (G := G) (φ := φ) a x z i
  obtain ⟨Cu, hCu, hevu⟩ := hu ψ hψs hψ0
  obtain ⟨Cf, hCf, hevf⟩ := hfr ψ hψs hψ0
  have h0t : (0 : Fibre) ∈ ψ.target := hψ0 ▸ ψ.toPartialEquiv.map_source hψs
  obtain ⟨ρψ, hρψ, hballψ⟩ := Metric.isOpen_iff.1 ψ.open_target 0 h0t
  have hsmall : ∀ C : ℝ, ∀ᶠ s : ℝ in endFilter (decide (i = 0)),
      C * Real.exp (-κ * |s|) < ρψ / 2 := by
    intro C
    have habs : Tendsto (fun s : ℝ ↦ |s|) (endFilter (decide (i = 0))) atTop := by
      unfold endFilter
      split_ifs
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have h1 : Tendsto (fun s : ℝ ↦ C * Real.exp (-κ * |s|)) (endFilter (decide (i = 0)))
        (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (habs.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul C
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (half_pos hρψ))
  obtain ⟨R₁, hR₁⟩ := exists_deep_of_eventually_endFilter i
    ((hevu.and hevf).and ((hsmall Cu).and (hsmall Cf)))
  set R' := max R₁ 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hsRU : UniqueDiffOn ℝ (Deep i R') := uniqueDiffOn_closedStrip'.inter (isOpen_deepLength i R')
  have hsRT : Deep i R' ⊆ endHalfStrip (decide (i = 0)) := deep_subset_endHalfStrip i hR'0
  set wu := chordFlowRawEnd B (u.toFun ∘ ec.toFun) with hwu
  set wf := chordFlowRawEnd B (f ∘ ec.toFun) with hwf
  have hdeep : ∀ q ∈ Deep i R',
      ((wu q ∈ ψ.source ∧ ‖ψ (wu q)‖ + ‖fderivWithin ℝ (ψ ∘ wu) closedStrip q‖ ≤
          Cu * Real.exp (-κ * |q.1|)) ∧
        (wf q ∈ ψ.source ∧ ‖ψ (wf q)‖ + ‖fderivWithin ℝ (ψ ∘ wf) closedStrip q‖ ≤
          Cf * Real.exp (-κ * |q.1|))) ∧
      (Cu * Real.exp (-κ * |q.1|) < ρψ / 2 ∧ Cf * Real.exp (-κ * |q.1|) < ρψ / 2) := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hR₁ q (lt_of_le_of_lt (le_max_left _ _) hq.2)
    exact ⟨⟨h1 q.2 hq.1, h2 q.2 hq.1⟩, h3, h4⟩
  have hwuS : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ wu (endHalfStrip (decide (i = 0))) :=
    contMDiffOn_chordFlowRawEnd B hform (u.smooth.comp ec.smooth.contMDiffOn ec.mapsTo_surface)
  have hwfS : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ wf (endHalfStrip (decide (i = 0))) :=
    contMDiffOn_chordFlowRawEnd B hform (hf.comp ec.smooth.contMDiffOn ec.mapsTo_surface)
  have hau : ContDiffOn ℝ 1 (ψ ∘ wu) (Deep i R') :=
    (contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (hwuS.mono hsRT)
      (fun q hq ↦ (hdeep q hq).1.1.1))).of_le (by simp)
  have haf : ContDiffOn ℝ 1 (ψ ∘ wf) (Deep i R') :=
    (contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (hwfS.mono hsRT)
      (fun q hq ↦ (hdeep q hq).1.2.1))).of_le (by simp)
  have hDeepD : ∀ (g : Point → Fibre) q, q ∈ Deep i R' →
      fderivWithin ℝ g (Deep i R') q = fderivWithin ℝ g closedStrip q := fun g q hq ↦
    fderivWithin_inter ((isOpen_deepLength i R').mem_nhds hq.2)
  have haur : ∀ q ∈ Deep i R', ‖(ψ ∘ wu) q‖ ≤ ρψ / 2 := fun q hq ↦
    (le_add_of_nonneg_right (norm_nonneg _)).trans ((hdeep q hq).1.1.2.trans (hdeep q hq).2.1.le)
  have hafr : ∀ q ∈ Deep i R', ‖(ψ ∘ wf) q‖ ≤ ρψ / 2 := fun q hq ↦
    (le_add_of_nonneg_right (norm_nonneg _)).trans ((hdeep q hq).1.2.2.trans (hdeep q hq).2.2.le)
  -- the chord flow read in the chart
  set Φ : ℝ × Fibre → Ambient := fun p ↦ incl (chordFlow B 0 p.1 (ψ.symm p.2)) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ (univ ×ˢ ball (0 : Fibre) ρψ) := by
    have hsymm : ContMDiffOn 𝓘(ℝ, Fibre) Iₛ ∞ ψ.symm ψ.target := ψ.symm.contMDiffOn
    have hfst : ContMDiff 𝓘(ℝ, ℝ × Fibre) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × Fibre → ℝ) :=
      contDiff_fst.contMDiff
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × Fibre) 𝓘(ℝ, Fibre) ∞ (Prod.snd : ℝ × Fibre → Fibre) :=
      contDiff_snd.contMDiff
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × Fibre) ((𝓘(ℝ).prod 𝓘(ℝ)).prod Iₛ) ∞
        (fun p : ℝ × Fibre ↦ (((0 : ℝ), p.1), ψ.symm p.2)) (univ ×ˢ ball (0 : Fibre) ρψ) :=
      ((contMDiff_const (c := (0 : ℝ))).prodMk hfst).contMDiffOn.prodMk
        (hsymm.comp hsnd.contMDiffOn (fun p hp ↦ hballψ hp.2))
    have h2 := (chordFlow_contMDiff B hform).comp_contMDiffOn h1
    exact contMDiffOn_iff_contDiffOn.1
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn h2)
  obtain ⟨CΦ, hCΦ, hΦb⟩ := exists_flowDifference_firstJet_bound Φ hρψ hΦs (half_pos hρψ).le
    (half_lt_self hρψ) (Deep i R') hsRU (fun q hq ↦ hq.1) (ψ ∘ wf) (ψ ∘ wu) haf hau hafr haur
  -- the ambient difference is the chord-flow difference on the deep end
  set eamb : Point → Ambient := fun y ↦ incl (f (ec.toFun y)) - incl (u.toFun (ec.toFun y))
    with heamb
  have hEqΦ : EqOn eamb (fun y ↦ Φ (y.2, (ψ ∘ wf) y) - Φ (y.2, (ψ ∘ wu) y)) (Deep i R') := by
    intro y hy
    have hinv : ∀ m ∈ ψ.source, ψ.symm (ψ m) = m := fun m hm ↦ ψ.toPartialEquiv.left_inv hm
    have hf' : f (ec.toFun y) = chordFlow B 0 y.2 (ψ.symm (ψ (wf y))) := by
      rw [hinv _ (hdeep y hy).1.2.1]
      exact (chordFlowRawEnd_recover B hform (f ∘ ec.toFun) y).symm
    have hu' : u.toFun (ec.toFun y) = chordFlow B 0 y.2 (ψ.symm (ψ (wu y))) := by
      rw [hinv _ (hdeep y hy).1.1.1]
      exact (chordFlowRawEnd_recover B hform (u.toFun ∘ ec.toFun) y).symm
    simp only [eamb, Φ, Function.comp_apply, hf', hu']
  -- the reading `Q`
  let := compactSpace_rotations''
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hK : IsCompact (range α) := isCompact_range (α).continuous
  have hfeat : ContDiffOn ℝ 1 (M.A.features ∘ ec.toFun) (Deep i R') :=
    ((M.A.contDiffOn_features.comp (ec.smooth.mono hsRT) (fun q hq ↦ ec.mapsTo_surface (hsRT hq))).of_le
      (by simp))
  have hfi : ContDiffOn ℝ ∞ (fun y ↦ incl (f (ec.toFun y))) (Deep i R') :=
    contMDiffOn_iff_contDiffOn.1 ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn
      (hf.comp (ec.smooth.contMDiffOn.mono hsRT) (fun q hq ↦ ec.mapsTo_surface (hsRT hq))))
  have hui : ContDiffOn ℝ ∞ (fun y ↦ incl (u.toFun (ec.toFun y))) (Deep i R') :=
    contMDiffOn_iff_contDiffOn.1 ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn
      (u.smooth.comp (ec.smooth.contMDiffOn.mono hsRT) (fun q hq ↦ ec.mapsTo_surface (hsRT hq))))
  obtain ⟨CQ, hCQ, hQb⟩ := Analysis.exists_fiberDifference_comp_firstJet_bound Q U hU hρ hQ
    (range α) hK hKU (r := ρ / 2) (A := 2 * ‖M.j‖) (half_pos hρ).le (half_lt_self hρ)
    (by positivity) (Deep i R') hsRU (M.A.features ∘ ec.toFun) eamb hfeat
    ((hfi.sub hui).of_le (by simp)) (fun q _ ↦ M.A.features_range_subset ⟨_, rfl⟩)
    (fun q hq ↦ hclose _ (ec.mapsTo_surface (hsRT hq)))
    (fun q hq ↦ norm_fderivWithin_features_end_le M i hR'0 hq)
  have hQ0 : ∀ y, Q ((M.A.features ∘ ec.toFun) y, 0) = 0 := fun y ↦
    hZero (M.A.parameters (ec.toFun y))
  have hfun : (fun y ↦ Q ((M.A.features ∘ ec.toFun) y, eamb y) -
      Q ((M.A.features ∘ ec.toFun) y, 0)) =
      (fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y))) ∘ ec.toFun := by
    funext y
    rw [hQ0, sub_zero]
    rfl
  refine ⟨CQ * (CΦ * (Cf + Cu)), R' + 1, fun q hqT hq1 ↦ ?_⟩
  have hq0 := (PolygonEndLocalization.mem_endHalfStrip_iff_signedEndLength i).1 hqT
  have hlen := signedEndLength_eq_abs i hq0.1
  have hqs : q ∈ Deep i R' := ⟨hq0.2, by show R' < _; rw [hlen]; linarith⟩
  have hexp : 0 ≤ Real.exp (-κ * |q.1|) := (Real.exp_pos _).le
  -- the ambient jet
  have hamb : ‖eamb q‖ + ‖fderivWithin ℝ eamb (Deep i R') q‖ ≤
      CΦ * (Cf + Cu) * Real.exp (-κ * |q.1|) := by
    rw [hEqΦ hqs, fderivWithin_congr hEqΦ (hEqΦ hqs)]
    refine (hΦb q hqs).trans ?_
    rw [hDeepD _ q hqs, hDeepD _ q hqs]
    have h1 := (hdeep q hqs).1.1.2
    have h2 := (hdeep q hqs).1.2.2
    have : (‖(ψ ∘ wf) q‖ + ‖fderivWithin ℝ (ψ ∘ wf) closedStrip q‖) +
        (‖(ψ ∘ wu) q‖ + ‖fderivWithin ℝ (ψ ∘ wu) closedStrip q‖) ≤
        (Cf + Cu) * Real.exp (-κ * |q.1|) := by
      simp only [Function.comp_apply] at h1 h2 ⊢
      linarith
    calc CΦ * ((‖(ψ ∘ wf) q‖ + ‖fderivWithin ℝ (ψ ∘ wf) closedStrip q‖) +
          (‖(ψ ∘ wu) q‖ + ‖fderivWithin ℝ (ψ ∘ wu) closedStrip q‖))
        ≤ CΦ * ((Cf + Cu) * Real.exp (-κ * |q.1|)) :=
          mul_le_mul_of_nonneg_left this hCΦ.le
      _ = CΦ * (Cf + Cu) * Real.exp (-κ * |q.1|) := by ring
  have hD : fderivWithin ℝ ((fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y))) ∘ ec.toFun)
      closedStrip q = fderivWithin ℝ (fun y ↦ Q ((M.A.features ∘ ec.toFun) y, eamb y) -
        Q ((M.A.features ∘ ec.toFun) y, 0)) (Deep i R') q := by
    rw [hfun, hDeepD _ q hqs]
  have hval : (fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y))) (ec.toFun q) =
      Q ((M.A.features ∘ ec.toFun) q, eamb q) - Q ((M.A.features ∘ ec.toFun) q, 0) := by
    rw [hQ0, sub_zero]
    rfl
  have hb₁ := hQb q hqs (1, 0) (by simp)
  have hb₂ := hQb q hqs (0, 1) (by simp)
  rw [hval, hD]
  have hfin : CQ * (‖eamb q‖ + ‖fderivWithin ℝ eamb (Deep i R') q‖) ≤
      CQ * (CΦ * (Cf + Cu)) * Real.exp (-(κ * |q.1|)) := by
    rw [← neg_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hamb hCQ.le
  simp only [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact ((le_add_of_nonneg_right (norm_nonneg _)).trans hb₁).trans hfin
  · exact ((le_add_of_nonneg_left (norm_nonneg _)).trans hb₁).trans hfin
  · exact ((le_add_of_nonneg_left (norm_nonneg _)).trans hb₂).trans hfin

end Model

end JainFirst.Unconditional.Polygon.Recover
