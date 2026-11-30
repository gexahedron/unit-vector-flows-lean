module

public import JainFirst.Unconditional.Polygon.Recover.NativeCoverage
public import JainFirst.Unconditional.Polygon.Orbit.TransportUniform
public import JainFirst.Unconditional.Polygon.Orbit.SelectedStableLaw

/-!
# `C⁰` closeness of transported nearby solutions (package R2, step (2a))

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §3.1 and §3.3 (a solution
`C⁰`-close to the centre of a chart lies in the image of the exponential tube over the reference
map: first step of the local coverage argument); Seidel, *Fukaya categories and Picard–Lefschetz
theory*, §9 (the moving domain is pulled back to the reference domain by the transport of the
family of domains).

* `eventually_transport_dist_lt`: for every `ε > 0`, every universal solution `s` near `s₀` (topology
  of `Cover.UniversalSolution`: seed, angles, filled map) has its domain parameter
  `p(s) = domainParameter hn s.d` in the transport chart of the normalized source of `s₀.d`, and the
  transported map `s.u ∘ τ_{p(s)}` is uniformly `ε`-close to the reference map `s₀.u` on the
  reference surface.
* `eventually_transport_incl_lt`: the same in the ambient inclusion (`sphereProductInclusion`, an
  isometry), the form used by the inverse tube reading.

Inputs: `Orbit.selected_hE` (uniform comparison of the explicit expanded discs along the source
transport), `UniversalSolution.filledMap_embed`, `Orbit.selectedGeometry_expand_embed` (the
expansions are the explicit ones), continuity of the filled map and of the domain parameter,
uniform continuity of the centre filled map on the compact closed disc, and `τ_{p₀} = id` on the
reference surface (`harmonicNormalizedSource_center_id`).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Cover JainFirst.DiscBoundaryExpansion

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Label" => Option V2.Label

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- **(2a) `C⁰` closeness of transported nearby solutions.** -/
theorem eventually_transport_dist_lt (s₀ : UniversalSolution G φ hn X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀,
      domainParameter hn s.d ∈ (harmonicNormalizedSource hn s₀.d).transportParameters ∧
      ∀ y ∈ s₀.d.val.surface,
        dist (s.u.toFun ((harmonicNormalizedSource hn s₀.d).discTransport
          (domainParameter hn s.d) y)) (s₀.u.toFun y) < ε := by
  have : CompactSpace closedDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hu := CompactSpace.uniformContinuous_of_continuous s₀.filledMap.continuous
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  have hp0 := harmonicNormalizedSource_center_mem hn s₀.d
  have hE := Orbit.selected_hE n hn s₀.d _ hp0 η hη
  have hpar : Tendsto (fun s : UniversalSolution G φ hn X ↦ domainParameter hn s.d) (𝓝 s₀)
      (𝓝 (harmonicNormalizedSourceCenter hn s₀.d)) := by
    rw [← domainParameter_self]
    exact ((continuous_domainParameter hn).comp
      (UniversalSolution.continuous_d (G := G) (φ := φ) (hn := hn) (X := X))).tendsto s₀
  have hF : ∀ᶠ s in 𝓝 s₀, dist s.filledMap s₀.filledMap < ε / 2 :=
    ((UniversalSolution.continuous_filledMap (G := G) (φ := φ) (hn := hn) (X := X)).tendsto
      s₀).eventually (ball_mem_nhds _ (half_pos hε))
  filter_upwards [hpar.eventually hE,
    hpar.eventually ((harmonicNormalizedSource_isOpen hn s₀.d).mem_nhds hp0), hF]
    with s hEs hps hFs
  refine ⟨hps, fun y hy ↦ ?_⟩
  obtain ⟨hbij, hleft, -, -, -, -⟩ := harmonicNormalizedSource_transport_realized hn s₀.d hps
  have hdom : (harmonicNormalizedSource hn s₀.d).domain (domainParameter hn s.d) = s.d.val :=
    source_domain_domainParameter hn s₀.d s.d
  have hdom₀ : (harmonicNormalizedSource hn s₀.d).domain (harmonicNormalizedSourceCenter hn s₀.d) =
      s₀.d.val := by
    rw [← domainParameter_self]
    exact source_domain_domainParameter hn s₀.d s₀.d
  have hwP : (harmonicNormalizedSource hn s₀.d).discTransport (domainParameter hn s.d) y ∈
      ((harmonicNormalizedSource hn s₀.d).domain (domainParameter hn s.d)).surface :=
    hbij.mapsTo hy
  have hw : (harmonicNormalizedSource hn s₀.d).discTransport (domainParameter hn s.d) y ∈
      s.d.val.surface := hdom ▸ hwP
  have h1 := s.filledMap_embed ⟨_, hw⟩
  have h2 := s₀.filledMap_embed ⟨y, hy⟩
  simp only at h1 h2
  rw [← h1, ← h2]
  have hA := (ContinuousMap.dist_apply_le_dist (f := s.filledMap) (g := s₀.filledMap)
    (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩)).trans_lt hFs
  have hB : dist (s₀.filledMap (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩))
      (s₀.filledMap (((selectedGeometry G φ s₀.a).expand n X s₀.d.val).embed ⟨y, hy⟩)) < ε / 2 := by
    apply hunif
    rw [Subtype.dist_eq, Orbit.selectedGeometry_expand_embed G φ s.a hn X,
      Orbit.selectedGeometry_expand_embed G φ s₀.a hn X, dist_eq_norm]
    have h := hEs _ hwP
    rw [hleft hy, harmonicNormalizedSource_center_id hn s₀.d hy, hdom, hdom₀] at h
    rw [← norm_neg, neg_sub]
    exact h
  linarith [dist_triangle (s.filledMap (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩))
    (s₀.filledMap (((selectedGeometry G φ s.a).expand n X s.d.val).embed ⟨_, hw⟩))
    (s₀.filledMap (((selectedGeometry G φ s₀.a).expand n X s₀.d.val).embed ⟨y, hy⟩))]

/-- **(2a) in the ambient inclusion** (the form read by the inverse tube). -/
theorem eventually_transport_incl_lt (s₀ : UniversalSolution G φ hn X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀,
      domainParameter hn s.d ∈ (harmonicNormalizedSource hn s₀.d).transportParameters ∧
      ∀ y ∈ s₀.d.val.surface,
        ‖sphereProductInclusion (Dart E) (s.u.toFun ((harmonicNormalizedSource hn s₀.d).discTransport
          (domainParameter hn s.d) y)) - sphereProductInclusion (Dart E) (s₀.u.toFun y)‖ < ε := by
  filter_upwards [eventually_transport_dist_lt s₀ hε] with s hs
  refine ⟨hs.1, fun y hy ↦ ?_⟩
  rw [← dist_eq_norm, (sphereProductInclusion_isometry (Dart E)).dist_eq]
  exact hs.2 y hy

end JainFirst.Unconditional.Polygon.Recover
