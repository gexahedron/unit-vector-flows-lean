module

public import JainFirst.Unconditional.Polygon.Recover.Recovery
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry

/-!
# Recovery of nearby solutions at an arbitrary zero of a native chart

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 3.1.6 and its
proof by the implicit function theorem (Theorem A.3.3; §3.2–3.3): a chart of the moduli space
centred at `u₀` describes the moduli space near every solution `u₁` it contains, because every
solution close to `u₁` is, read through the same tube, a small perturbation of the coordinate of
`u₁` in the same chart; Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9k (the same
parametrized charts at all points of the universal moduli space).

This generalizes `SelectedNativeChart.recoversNear` (recovery near the CENTRE of a native chart)
to every zero `b₁ = (ξ₁, p₁)` of the chart in its universal neighbourhood whose domain parameter
and value read are within the good radius of the chart.

* `eventually_transport_dist_lt_at`: `C⁰` closeness of transported nearby solutions at an
  arbitrary base solution `s₁` whose domain parameter is in the transport chart of `d₀`
  (`Orbit.selected_hE` at the domain parameter of `s₁`).
* **`SelectedNativeChart.exists_goodRecovery`**: there is a radius `ρ > 0` such that for every
  universal solution `s₁` of the profile of the centre represented by a state `ξ₁` with
  `(s₁.a, (ξ₁, p(s₁))) ∈ c.U` and `‖p(s₁) - p₀‖ + ‖T.read ξ₁‖ < ρ`, every solution `s` of the same
  profile near `s₁` is represented by a state `ξ` with `‖ξ - ξ₁‖ < ε`, `‖p(s) - p(s₁)‖ < ε`, a zero
  of the literal section at `s.a`. Steps: value field of `s.u ∘ τ_{p(s)}` relative to the centre
  reference map (`exists_valueField_data`), end decay (`valueField_end_decay`), weighted membership
  (`exists_polygonW1p_of_end_decay`), exact zero (`c.exact`), and the Sobolev upgrade at `b₁`
  (`Recover.exists_norm_sub_le_of_affineSection_zero` with base point `b₁`, Fredholm state
  derivative from `c.regular`), with uniform continuity of the inverse tube reading `Q`.
-/

public noncomputable section

open Filter Function Manifold Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Centre
  JainFirst.Unconditional.Polygon.Cover JainFirst.Unconditional.Polygon.Capping
  JainFirst.Unconditional.Polygon.Recover JainFirst.DiscBoundaryExpansion

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "incl" => sphereProductInclusion (Dart E)
local notation "Iₛ" => sphereProductModel (Dart E)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- **`C⁰` closeness of transported nearby solutions at an arbitrary base solution.** -/
theorem eventually_transport_dist_lt_at (d₀ : NormalizedDomain n) (s₁ : UniversalSolution G φ hn X)
    (hp₁ : domainParameter hn s₁.d ∈ (harmonicNormalizedSource hn d₀).transportParameters)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₁,
      domainParameter hn s.d ∈ (harmonicNormalizedSource hn d₀).transportParameters ∧
      ∀ y ∈ d₀.val.surface,
        dist (s.u.toFun ((harmonicNormalizedSource hn d₀).discTransport (domainParameter hn s.d) y))
          (s₁.u.toFun ((harmonicNormalizedSource hn d₀).discTransport
            (domainParameter hn s₁.d) y)) < ε := by
  have : CompactSpace closedDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hu := CompactSpace.uniformContinuous_of_continuous s₁.filledMap.continuous
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  have hE := Orbit.selected_hE n hn d₀ _ hp₁ η hη
  have hpar : Tendsto (fun s : UniversalSolution G φ hn X ↦ domainParameter hn s.d) (𝓝 s₁)
      (𝓝 (domainParameter hn s₁.d)) :=
    ((continuous_domainParameter hn).comp
      (UniversalSolution.continuous_d (G := G) (φ := φ) (hn := hn) (X := X))).tendsto s₁
  have hF : ∀ᶠ s in 𝓝 s₁, dist s.filledMap s₁.filledMap < ε / 2 :=
    ((UniversalSolution.continuous_filledMap (G := G) (φ := φ) (hn := hn) (X := X)).tendsto
      s₁).eventually (ball_mem_nhds _ (half_pos hε))
  filter_upwards [hpar.eventually hE,
    hpar.eventually ((harmonicNormalizedSource_isOpen hn d₀).mem_nhds hp₁), hF]
    with s hEs hps hFs
  refine ⟨hps, fun y hy ↦ ?_⟩
  obtain ⟨hbij, hleft, -, -, -, -⟩ := harmonicNormalizedSource_transport_realized hn d₀ hps
  obtain ⟨hbij₁, -, -, -, -, -⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp₁
  have hdom : (harmonicNormalizedSource hn d₀).domain (domainParameter hn s.d) = s.d.val :=
    source_domain_domainParameter hn d₀ s.d
  have hdom₁ : (harmonicNormalizedSource hn d₀).domain (domainParameter hn s₁.d) = s₁.d.val :=
    source_domain_domainParameter hn d₀ s₁.d
  have hwP : (harmonicNormalizedSource hn d₀).discTransport (domainParameter hn s.d) y ∈
      ((harmonicNormalizedSource hn d₀).domain (domainParameter hn s.d)).surface :=
    hbij.mapsTo hy
  have hw : (harmonicNormalizedSource hn d₀).discTransport (domainParameter hn s.d) y ∈
      s.d.val.surface := hdom ▸ hwP
  have hw₁P : (harmonicNormalizedSource hn d₀).discTransport (domainParameter hn s₁.d) y ∈
      ((harmonicNormalizedSource hn d₀).domain (domainParameter hn s₁.d)).surface :=
    hbij₁.mapsTo hy
  have hw₁ : (harmonicNormalizedSource hn d₀).discTransport (domainParameter hn s₁.d) y ∈
      s₁.d.val.surface := hdom₁ ▸ hw₁P
  have h1 := s.filledMap_embed ⟨_, hw⟩
  have h2 := s₁.filledMap_embed ⟨_, hw₁⟩
  simp only at h1 h2
  rw [← h1, ← h2]
  have hA := (ContinuousMap.dist_apply_le_dist (f := s.filledMap) (g := s₁.filledMap)
    (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩)).trans_lt hFs
  have hB : dist (s₁.filledMap (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩))
      (s₁.filledMap (((selectedGeometry G φ s₁.a).expand n X s₁.d.val).embed ⟨_, hw₁⟩)) <
        ε / 2 := by
    apply hunif
    rw [Subtype.dist_eq, Orbit.selectedGeometry_expand_embed G φ s.a hn X,
      Orbit.selectedGeometry_expand_embed G φ s₁.a hn X, dist_eq_norm]
    have h := hEs _ hwP
    rw [hleft hy, hdom, hdom₁] at h
    rw [← norm_neg, neg_sub]
    exact h
  linarith [dist_triangle (s.filledMap (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩))
    (s₁.filledMap (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩))
    (s₁.filledMap (((selectedGeometry G φ s₁.a).expand n X s₁.d.val).embed ⟨_, hw₁⟩))]

private theorem exists_polygon_of_eq₃ (a : Λ) {d d' : PolygonDomain n} (hd : d' = d)
    {e e' : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)} (he : e = e')
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e) :
    ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d')
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e', w.toFun = u.toFun := by
  subst hd
  subst he
  exact ⟨u, rfl⟩

/-- Uniform continuity of a continuous function of two variables on a compact rectangle, in the
second variable. -/
theorem exists_dist_lt_of_continuousOn_prod {P F R : Type} [MetricSpace P] [MetricSpace F]
    [MetricSpace R] (Q : P × F → R) {K : Set P} {L : Set F} (hK : IsCompact K) (hL : IsCompact L)
    (hQ : ContinuousOn Q (K ×ˢ L)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ q ∈ K, ∀ w ∈ L, ∀ w' ∈ L, dist w w' < δ → dist (Q (q, w)) (Q (q, w')) < η := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod hL).uniformContinuousOn_of_continuous hQ) η hη
  refine ⟨δ, hδ, fun q hq w hw w' hw' hww ↦ h (q, w) ⟨hq, hw⟩ (q, w') ⟨hq, hw'⟩ ?_⟩
  rw [Prod.dist_eq, dist_self]
  exact max_lt hδ hww

set_option maxHeartbeats 8000000 in
/-- **Recovery at an arbitrary good zero of a native chart.** -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.exists_goodRecovery
    {s₀ : UniversalSolution G φ hn X} (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) :
    ∃ ρ > (0 : ℝ), ∀ (s₁ : UniversalSolution G φ hn X) (ξ₁ : c.model.W),
      s₁.profile = s₀.profile →
      (s₁.a, (ξ₁, domainParameter hn s₁.d)) ∈ c.U →
      ‖domainParameter hn s₁.d - harmonicNormalizedSourceCenter hn s₀.d‖ +
          ‖c.model.T.read ξ₁‖ < ρ →
      EqOn (c.model.T.map ξ₁ ∘ (harmonicNormalizedSource hn s₀.d).discTransportInverse
        (domainParameter hn s₁.d)) s₁.u.toFun s₁.d.val.surface →
      ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₁, s.profile = s₁.profile → ∃ ξ : c.model.W,
        ‖ξ - ξ₁‖ < ε ∧ ‖domainParameter hn s.d - domainParameter hn s₁.d‖ < ε ∧
        c.model.sectionMap (s.a, (ξ, domainParameter hn s.d)) = 0 ∧
        EqOn (c.model.T.map ξ ∘ (harmonicNormalizedSource hn s₀.d).discTransportInverse
          (domainParameter hn s.d)) s.u.toFun s.d.val.surface := by
  classical
  set M := c.model with hM
  set Src := harmonicNormalizedSource hn s₀.d with hSrc
  set p₀ := harmonicNormalizedSourceCenter hn s₀.d with hp₀
  -- the value field data
  obtain ⟨ρ, hρ, U, hU, Q, hQ, hKU, hZero, εv, hεv, hεvρ, hvf⟩ := exists_valueField_data M
  have hcomp : CompactSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
    let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
      isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    let eR := stiefelTwoHomeomorphSpecialOrthogonalGroup
    exact ⟨by simpa only [image_univ, eR.surjective.range_eq] using
      isCompact_univ.image eR.continuous⟩
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hK : IsCompact (range (graphPolygonRotationParameters (ι := Fin (n + 1)) (E := E))) :=
    isCompact_range (graphPolygonRotationParameters (ι := Fin (n + 1)) (E := E)).continuous
  -- region and value radius
  obtain ⟨εR, hεR, hregion⟩ := M.exists_mem_region
  set θ₀ := min εR c.valueRadius / 2 with hθ₀
  have hθ₀pos : 0 < θ₀ := half_pos (lt_min hεR c.valueRadius_pos)
  obtain ⟨εQ, hεQ, -, hQsmall⟩ := exists_small_of_continuousOn Q hU hρ hQ.continuousOn hK hKU
    (fun q hq ↦ by obtain ⟨p, rfl⟩ := hq; exact hZero p) (half_pos hθ₀pos)
  set ε₁ := min εv εQ / 2 with hε₁
  have hε₁pos : 0 < ε₁ := half_pos (lt_min hεv hεQ)
  -- the tube radius for the base states
  obtain ⟨ρT, hρT, htube⟩ := Orbit.polygonValueTube_map_close G φ M.A (FloerGeometry.sideLabels X)
    M.T M.tube_eq hε₁pos
  have hmap0 : ∀ y ∈ s₀.d.val.surface, M.T.map 0 y = s₀.u.toFun y := by
    intro y hy
    rw [PolygonValueTube.map, M.T.valueAt_eq hy, map_zero]
    change M.T.tube (y, 0) = _
    rw [M.tube_eq]
    exact M.A.tube_zero G φ (FloerGeometry.sideLabels X) hy
  refine ⟨min ρT (θ₀ / 2), lt_min hρT (half_pos hθ₀pos), ?_⟩
  intro s₁ ξ₁ hprof₁ hU₁ hgood hmap₁ ε hε
  set p₁ := domainParameter hn s₁.d with hp₁def
  have hb₁V : (ξ₁, p₁) ∈ M.valueRegion c.valueRadius := (c.U_subset hU₁).2
  have hb₁R : (ξ₁, p₁) ∈ M.region := hb₁V.1
  have hp₁T : p₁ ∈ Src.transportParameters := (M.region_subset hb₁R).2
  have hread₁ : ‖M.T.read ξ₁‖ < ρT :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans_lt (hgood.trans_le (min_le_left _ _))
  have hp₁p₀ : ‖p₁ - p₀‖ < θ₀ / 2 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hgood.trans_le (min_le_right _ _))
  obtain ⟨hbij₁, hleft₁, hright₁, hsides₁, hτs₁, -⟩ :=
    harmonicNormalizedSource_transport_realized hn s₀.d hp₁T
  have hdom₁ : Src.domain p₁ = s₁.d.val := source_domain_domainParameter hn s₀.d s₁.d
  -- the transported base map is the tube map of `ξ₁`
  have hf₁ : ∀ y ∈ s₀.d.val.surface, s₁.u.toFun (Src.discTransport p₁ y) = M.T.map ξ₁ y := by
    intro y hy
    have hw : Src.discTransport p₁ y ∈ s₁.d.val.surface := hdom₁ ▸ hbij₁.mapsTo hy
    have h := hmap₁ hw
    simp only [Function.comp_apply] at h
    rw [← h, hleft₁ hy]
  have hclose₁ : ∀ y ∈ s₀.d.val.surface,
      ‖incl (s₁.u.toFun (Src.discTransport p₁ y)) - incl (s₀.u.toFun y)‖ < ε₁ := by
    intro y hy
    rw [hf₁ y hy, ← dist_eq_norm, (sphereProductInclusion_isometry (Dart E)).dist_eq,
      ← hmap0 y hy]
    exact htube ξ₁ hread₁ y hy
  -- the value field of the base solution is the read of `ξ₁`
  set f₁ : ℂ → Dart E → UnitSphere := s₁.u.toFun ∘ Src.discTransport p₁ with hf₁def
  have hmaps₁ : MapsTo (Src.discTransport p₁) s₀.d.val.surface s₁.d.val.surface :=
    hdom₁ ▸ hbij₁.mapsTo
  have hf₁s : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ f₁ s₀.d.val.surface :=
    s₁.u.smooth.comp hτs₁.contMDiffOn hmaps₁
  have hε₁v : ε₁ ≤ εv := by
    rw [hε₁]
    linarith [min_le_left εv εQ, hεv]
  have hε₁Q : ε₁ ≤ εQ := by
    rw [hε₁]
    linarith [min_le_right εv εQ, hεQ]
  obtain ⟨-, hv₁tube, -⟩ := hvf f₁ hf₁s fun y hy ↦ (hclose₁ y hy).trans_le hε₁v
  have hreadv₁ : ∀ y (hy : y ∈ s₀.d.val.surface), M.T.read ξ₁ ⟨y, hy⟩ =
      Q (M.A.features y, incl (f₁ y) - incl (s₀.u.toFun y)) := by
    intro y hy
    have hball₁ : M.T.read ξ₁ ⟨y, hy⟩ ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) M.T.radius := by
      rw [mem_ball, dist_zero_right]
      exact ((M.T.read ξ₁).norm_coe_le_norm ⟨y, hy⟩).trans_lt
        ((M.region_subset hb₁R).1)
    obtain ⟨hball₂, heq₂⟩ := hv₁tube y hy
    refine M.T.tube_injective y hy hball₁ hball₂ ?_
    change M.T.tube (y, M.T.read ξ₁ ⟨y, hy⟩) = M.T.tube (y, _)
    rw [heq₂]
    have h := hf₁ y hy
    rw [PolygonValueTube.map, M.T.valueAt_eq hy] at h
    exact h.symm
  -- the exact zero at the base
  obtain ⟨w₁, hw₁⟩ := exists_polygon_of_eq₃ (G := G) (φ := φ) (X := X) s₁.a hdom₁ rfl s₁.u
  have hzero₁ : M.sectionMap (s₁.a, (ξ₁, p₁)) = 0 := by
    refine c.exact (ξ₁, p₁) hb₁R hb₁V.2 s₁.a _ w₁ ?_
    intro y hy
    rw [hw₁]
    exact (hmap₁ (hdom₁ ▸ hy)).symm
  -- the Sobolev upgrade at the base zero
  obtain ⟨hCD₁, -, hFred₁, -⟩ := c.regular _ hU₁
  have hderiv₁ : fderiv ℝ (fun q ↦ M.sectionMap (s₁.a, q)) (ξ₁, p₁) =
      (fderiv ℝ M.sectionMap (s₁.a, (ξ₁, p₁))).comp
        (ContinuousLinearMap.inr ℝ Λ (M.W × (Fin (n - 2) → ℝ))) :=
    ((hCD₁.differentiableAt (by simp)).hasFDerivAt.comp (ξ₁, p₁)
      (hasFDerivAt_prodMk_right s₁.a (ξ₁, p₁))).fderiv
  obtain ⟨K₁, hK₁, ρ₁, hρ₁, hest⟩ := exists_norm_sub_le_of_affineSection_zero
    (harmonicPolygonSobolevData s₀.d.val hn (selectedWeight G φ)) s₀.d.val 4
    (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A s₀.u.onSide)
    (graphPolygonSectionBackground (E := E) hn s₀.d M.j)
    (graphPolygonSectionRead hn s₀.d (selectedWeight G φ) 4
      (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A s₀.u.onSide)
      (PolygonValueTube.read M.T)) M.window
    M.isOpen_modelDomain M.h₀ M.h₁ M.isOpen_modelDomain M.hH₁ s₁.a (ξ₁, p₁) hb₁R hb₁R
    hzero₁ (by rw [hderiv₁]; exact hFred₁) M.featureRead_injective
  -- uniform continuity of the inverse tube reading
  set θ := min (min (ρ₁ / 4) (ε / (8 * K₁))) (min (θ₀ / 4) (ε / 2)) with hθ
  have hθpos : 0 < θ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (half_pos hε))
  have hρ2 : (0 : ℝ) < ρ / 2 := half_pos hρ
  obtain ⟨εU, hεU, hQunif⟩ := exists_dist_lt_of_continuousOn_prod Q hK
    (isCompact_closedBall (0 : Dart E → Vec3) (ρ / 2))
    (hQ.continuousOn.mono (prod_mono hKU (closedBall_subset_ball (half_lt_self hρ)))) hθpos
  -- the end rates
  obtain ⟨γ, hδγ, hrate⟩ := exists_selectedEndRate G φ
  set κ := (selectedWeight G φ + γ) / 2 with hκ
  have hκpos : 0 < κ := by
    have := selectedWeight_pos G φ
    rw [hκ]
    linarith
  have hκδ : selectedWeight G φ < κ := by rw [hκ]; linarith
  have hκγ : κ < γ := by rw [hκ]; linarith
  -- eventual conditions on the nearby solution
  have hpar : Tendsto (fun s : UniversalSolution G φ hn X ↦ domainParameter hn s.d) (𝓝 s₁)
      (𝓝 p₁) :=
    ((continuous_domainParameter hn).comp
      (UniversalSolution.continuous_d (G := G) (φ := φ) (hn := hn) (X := X))).tendsto s₁
  have ha : ∀ᶠ s in 𝓝 s₁, dist s.a s₁.a < θ :=
    (UniversalSolution.continuous_a (G := G) (φ := φ) (hn := hn) (X := X)).continuousAt.eventually_mem
      (ball_mem_nhds _ hθpos)
  have hp : ∀ᶠ s in 𝓝 s₁, dist (domainParameter hn s.d) p₁ < θ :=
    hpar.eventually (ball_mem_nhds _ hθpos)
  filter_upwards [eventually_transport_dist_lt_at s₀.d s₁ hp₁T (lt_min hε₁pos hεU), ha, hp]
    with s hs has hps hprof
  obtain ⟨hpT, hclose⟩ := hs
  set p := domainParameter hn s.d with hpdef
  obtain ⟨hbij, hleft, hright, hsides, hτs, -⟩ :=
    harmonicNormalizedSource_transport_realized hn s₀.d hpT
  have hdom : Src.domain p = s.d.val := source_domain_domainParameter hn s₀.d s.d
  -- the transported map
  set f : ℂ → Dart E → UnitSphere := s.u.toFun ∘ Src.discTransport p with hfdef
  have hmaps : MapsTo (Src.discTransport p) s₀.d.val.surface s.d.val.surface :=
    hdom ▸ hbij.mapsTo
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ f s₀.d.val.surface :=
    s.u.smooth.comp hτs.contMDiffOn hmaps
  have hclosef : ∀ y ∈ s₀.d.val.surface, ‖incl (f y) - incl (f₁ y)‖ < min ε₁ εU := by
    intro y hy
    rw [← dist_eq_norm, (sphereProductInclusion_isometry (Dart E)).dist_eq]
    exact hclose y hy
  have hcloseU : ∀ y ∈ s₀.d.val.surface, ‖incl (f y) - incl (s₀.u.toFun y)‖ < 2 * ε₁ := by
    intro y hy
    have h1 := (hclosef y hy).trans_le (min_le_left _ _)
    have h2 := hclose₁ y hy
    calc ‖incl (f y) - incl (s₀.u.toFun y)‖
        ≤ ‖incl (f y) - incl (f₁ y)‖ + ‖incl (f₁ y) - incl (s₀.u.toFun y)‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
          exact dist_triangle _ _ _
      _ < 2 * ε₁ := by
          have : ‖incl (f₁ y) - incl (s₀.u.toFun y)‖ < ε₁ := h2
          linarith
  have h2ε₁v : 2 * ε₁ ≤ εv := by
    rw [hε₁]
    linarith [min_le_left εv εQ]
  have h2ε₁Q : 2 * ε₁ ≤ εQ := by
    rw [hε₁]
    linarith [min_le_right εv εQ]
  have hcloseV : ∀ y ∈ s₀.d.val.surface, ‖incl (f y) - incl (s₀.u.toFun y)‖ < εv :=
    fun y hy ↦ (hcloseU y hy).trans_le h2ε₁v
  obtain ⟨hvs, hvtube, hvplanes⟩ := hvf f hf hcloseV
  set v : ℂ → Dart E → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ Q (M.A.features y, incl (f y) - incl (s₀.u.toFun y)) with hv
  -- the chords of `s` are those of `s₀`
  have hc : ChartCentredAt c.toUniversalChart s₀ := c.toUniversalChart_centredAt
  obtain ⟨hx, hz⟩ := chords_of_profile c.toUniversalChart s₀ s hc (hprof.trans hprof₁)
  have hends : (selectedGeometry G φ s.a).endPaths X s.x s.z =
      (selectedGeometry G φ s₀.a).endPaths X s₀.x s₀.z := by
    have hz' : s.z = selectedGeneratorsSeedEquiv G φ s₀.a s.a _ _ s₀.z := hz
    rw [show s.x = fun i ↦ selectedGeneratorsSeedEquiv G φ s₀.a s.a _ _ (s₀.x i) from funext hx, hz',
      selectedGeometry_endPaths_seed]
  -- (2c) end decay of the value field
  have hdec : ∀ i : Fin (n + 1), ∃ rate C R₀ : ℝ, selectedWeight G φ < rate ∧
      ∀ q ∈ endHalfStrip (decide (i = 0)), R₀ ≤ |q.1| →
        ‖(v ((((selectedGeometry G φ s₀.a).polygonData n X s₀.d.val).endChart i).toFun q),
          fderivWithin ℝ (v ∘ (((selectedGeometry G φ s₀.a).polygonData n X s₀.d.val).endChart i).toFun)
            closedStrip q (1, 0),
          fderivWithin ℝ (v ∘ (((selectedGeometry G φ s₀.a).polygonData n X s₀.d.val).endChart i).toFun)
            closedStrip q (0, 1))‖ ≤ C * Real.exp (-(rate * |q.1|)) := by
    intro i
    have hu := hrate s₀.a hn X s₀.x s₀.z s₀.d.val s₀.u i κ hκpos hκγ
    have hs' := hrate s.a hn X s.x s.z s.d.val s.u i κ hκpos hκγ
    have hm : (selectedGeometry G φ s.a).endPaths X s.x s.z i chordStart =
        (selectedGeometry G φ s₀.a).endPaths X s₀.x s₀.z i chordStart := by rw [hends]
    rw [hm] at hs'
    have hfr := selectedEndRate_transport G φ s₀.a s.a hn X s₀.d p hdom i _ s.u.toFun hs'
    obtain ⟨C, R₀, hCR⟩ := valueField_end_decay M hρ hU Q hQ hKU hZero hf
      (fun y hy ↦ (hcloseV y hy).le.trans hεvρ) i hκpos hu hfr
    exact ⟨κ, C, R₀, hκδ, hCR⟩
  -- (2d) weighted membership
  obtain ⟨ξ, hξ⟩ := exists_polygonW1p_of_end_decay
    ((selectedGeometry G φ s₀.a).polygonData n X s₀.d.val)
    (harmonicPolygonSobolevData_valid s₀.d.val hn (selectedWeight G φ))
    (harmonicPolygonSobolevData_cylindricalOnEnds hn _ (selectedWeight G φ)
      (fun i q hq ↦ selected_endChart_eq_harmonic (G := G) (φ := φ) (X := X) (hn := hn) s₀.a
        s₀.d.val i hq.2))
    (harmonicAffineEndRadii s₀.d.val hn)
    (fun i q hq ↦ selected_endChart_eq_harmonic (G := G) (φ := φ) (X := X) (hn := hn) s₀.a
      s₀.d.val i hq.2)
    (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A s₀.u.onSide) 4
    (by norm_num) (fun i ↦ selected_endChart_sides (G := G) (φ := φ) (X := X) (hn := hn) s₀.a
      s₀.d.val i) hvs
    (fun j y hy ↦ hvplanes j y hy (by
      have := s.u.onSide j (hdom ▸ hsides j hy)
      exact this))
    hdec
  -- the read of `ξ` is the value field
  have hread : ∀ y (hy : y ∈ s₀.d.val.surface), M.T.read ξ ⟨y, hy⟩ = v y :=
    fun y hy ↦ M.T.read_realizes v ξ hvs hξ ⟨y, hy⟩
  have hmap : ∀ y ∈ s₀.d.val.surface, M.T.map ξ y = f y := by
    intro y hy
    rw [PolygonValueTube.map, M.T.valueAt_eq hy, hread y hy]
    exact (hvtube y hy).2
  have hEq : EqOn (M.T.map ξ ∘ Src.discTransportInverse p) s.u.toFun s.d.val.surface := by
    intro w hw
    have hw' : w ∈ (Src.domain p).surface := hdom ▸ hw
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hw'
    simp only [Function.comp_apply]
    rw [hleft hy, hmap y hy]
    rfl
  -- smallness of the read
  have hreadsmall : ‖M.T.read ξ‖ ≤ θ₀ / 2 := by
    refine (BoundedContinuousFunction.norm_le (half_pos hθ₀pos).le).2 fun y ↦ ?_
    rw [hread y.val y.property]
    exact (hQsmall _ (M.A.features_range_subset ⟨_, rfl⟩) _
      ((hcloseU y.val y.property).trans_le h2ε₁Q)).le
  -- closeness of the reads
  have hreaddiff : ‖M.T.read ξ - M.T.read ξ₁‖ ≤ θ := by
    refine (BoundedContinuousFunction.norm_le hθpos.le).2 fun y ↦ ?_
    rw [sub_apply, hread y.val y.property, hreadv₁ y.val y.property,
      ← dist_eq_norm]
    have hm₁ : incl (f y.val) - incl (s₀.u.toFun y.val) ∈
        closedBall (0 : Dart E → Vec3) (ρ / 2) := by
      rw [mem_closedBall, dist_zero_right]
      exact (hcloseV y.val y.property).le.trans hεvρ
    have hm₂ : incl (f₁ y.val) - incl (s₀.u.toFun y.val) ∈
        closedBall (0 : Dart E → Vec3) (ρ / 2) := by
      rw [mem_closedBall, dist_zero_right]
      exact ((hclose₁ y.val y.property).le.trans hε₁v).trans hεvρ
    refine (hQunif _ (M.A.features_range_subset ⟨_, rfl⟩) _ hm₁ _ hm₂ ?_).le
    rw [dist_eq_norm, sub_sub_sub_cancel_right]
    exact (hclosef y.val y.property).trans_le (min_le_right _ _)
  have hps' : ‖p - p₁‖ < θ := by rw [← dist_eq_norm]; exact hps
  have hθθ₀ : θ ≤ θ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₀εR : θ₀ ≤ εR / 2 := by
    rw [hθ₀]
    linarith [min_le_left εR c.valueRadius]
  have hθ₀vR : θ₀ ≤ c.valueRadius / 2 := by
    rw [hθ₀]
    linarith [min_le_right εR c.valueRadius]
  have hsum : ‖(ξ, p).2 - p₀‖ + ‖M.T.read (ξ, p).1‖ < εR := by
    simp only
    have h1 : ‖p - p₀‖ ≤ ‖p - p₁‖ + ‖p₁ - p₀‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    linarith
  have hreg : (ξ, p) ∈ M.region := hregion (ξ, p) hsum
  have hval : ‖M.T.read ξ‖ < c.valueRadius := by linarith
  -- the exact zero at the nearby seed
  obtain ⟨w, hw⟩ := exists_polygon_of_eq₃ (G := G) (φ := φ) (X := X) s.a hdom rfl s.u
  have hzero : M.sectionMap (s.a, (ξ, p)) = 0 := by
    refine c.exact (ξ, p) hreg hval s.a _ w ?_
    intro y hy
    rw [hw]
    exact (hEq (hdom ▸ hy)).symm
  -- Sobolev closeness to the base zero
  have hΛ := M.norm_featureRead_le ((ξ, p) - (ξ₁, p₁))
  have e1 : ((ξ, p) - (ξ₁, p₁)).2 = p - p₁ := rfl
  have e2 : M.T.read ((ξ, p) - (ξ₁, p₁)).1 = M.T.read ξ - M.T.read ξ₁ := map_sub M.T.read ξ ξ₁
  rw [e1, e2] at hΛ
  have hΛlt : ‖spatialFeatureRead (harmonicPolygonSobolevData s₀.d.val hn (selectedWeight G φ))
      s₀.d.val 4 (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A s₀.u.onSide)
      (graphPolygonSectionRead hn s₀.d (selectedWeight G φ) 4
        (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A s₀.u.onSide)
        (PolygonValueTube.read M.T)) ((ξ, p) - (ξ₁, p₁))‖ ≤ 2 * θ := by
    refine hΛ.trans ?_
    linarith
  have hθρ₁ : θ ≤ ρ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hnorm := hest s.a (ξ, p) hzero (by linarith)
  have ha' : ‖s.a - s₁.a‖ < θ := by rw [← dist_eq_norm]; exact has
  have hθε : θ ≤ ε / (8 * K₁) := (min_le_left _ _).trans (min_le_right _ _)
  have hbound : ‖(ξ, p) - (ξ₁, p₁)‖ < ε := by
    have h3 : K₁ * (2 * θ + θ) ≤ 3 * ε / 8 := by
      have := mul_le_mul_of_nonneg_left hθε hK₁.le
      rw [show K₁ * (ε / (8 * K₁)) = ε / 8 by field_simp] at this
      linarith
    calc ‖(ξ, p) - (ξ₁, p₁)‖ ≤ K₁ * (‖spatialFeatureRead (harmonicPolygonSobolevData s₀.d.val hn
          (selectedWeight G φ)) s₀.d.val 4
          (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A s₀.u.onSide)
          (graphPolygonSectionRead hn s₀.d (selectedWeight G φ) 4
            (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A s₀.u.onSide)
            (PolygonValueTube.read M.T)) ((ξ, p) - (ξ₁, p₁))‖ + ‖s.a - s₁.a‖) := hnorm
      _ ≤ K₁ * (2 * θ + θ) := by
          apply mul_le_mul_of_nonneg_left _ hK₁.le
          linarith
      _ < ε := by linarith
  have hξ1 : ‖ξ - ξ₁‖ < ε := by
    have := norm_fst_le ((ξ, p) - (ξ₁, p₁))
    simp only [Prod.fst_sub] at this
    linarith
  have hθε2 : θ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨ξ, hξ1, by linarith, hzero, hEq⟩

end JainFirst.Unconditional.Polygon.Regular
