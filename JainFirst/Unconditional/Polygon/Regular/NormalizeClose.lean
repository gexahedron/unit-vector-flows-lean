module

public import JainFirst.Unconditional.Polygon.Regular.MobiusRatio
public import JainFirst.Unconditional.Polygon.Cover.LocalReduction
import all JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-!
# Expanded-disc comparison along the stable normalization

Source: the quotient of the polygon configurations by the disc automorphisms is taken through
the normalization of three marked points (Seidel, *Fukaya categories and Picard–Lefschetz theory*,
§9e–9g; McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §6.2); continuity of this
normalization in the topology of the compactified (expanded) discs is what makes the quotient
chart of a moduli space open.

For a stable domain `d` with normalized domain `e = e_d`, normalized source `Src` of `e`, and a
nearby domain `d'` with normalized domain `e'` at the transport parameter `p' = p(e')`, the map
`z ↦ h_{d'} (τ_{p'} z)` of the surface of `e` (inverse normalizer of `d'` after the source transport)
is compared with `h_d` in the explicit expansions:

* `exists_eventually_uniform` (generic): joint continuity at `{x₀} × Y`, `Y` compact, gives a
  uniform modulus in the second variable for all `x` near `x₀`.
* **`eventually_normalizer_expand_close`**: `‖expandPoint d' (h_{d'} (τ_{p'} z)) - expandPoint d (h_d z)‖ < η`
  uniformly in `z` on the surface of `e`, for `d'` near `d`. Proof: `Orbit.norm_expandPoint_sub_le`;
  the inverse normalizers converge uniformly (`continuousAt_invNormalizer`); the transport converges
  to the identity (`Orbit.transportUniformAt` at the centre); the puncture arguments split as the
  argument of the Möbius puncture quotient (`arg_invNormalizer_sub`, continuous by
  `continuousAt_invNormalizerRatio` and `invNormalizerRatio_mem_slitPlane`) plus the transported
  argument (`Orbit.transportArgUniformAt` at the centre).
-/

public noncomputable section

open Complex Filter Function Metric Set Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.DiscBoundaryExpansion JainFirst.Unconditional.Polygon.Cover

/-- **A uniform modulus from joint continuity on `{x₀} × Y`, `Y` compact.** -/
theorem exists_eventually_uniform {X Y Z : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    [CompactSpace Y] [PseudoMetricSpace Z] {F : X × Y → Z} {x₀ : X}
    (hF : ∀ y, ContinuousAt F (x₀, y)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∀ y y' : Y, dist y' y < δ → dist (F (x, y')) (F (x₀, y)) < η := by
  have h1 := Orbit.eventually_forall_dist_lt_of_continuousAt isCompact_univ
    (fun y _ ↦ hF y) (half_pos hη)
  have hc : Continuous (fun y : Y ↦ F (x₀, y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact ContinuousAt.comp (g := F) (hF y) (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) (η / 2) (half_pos hη)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1] with x hx y y' hyy
  calc dist (F (x, y')) (F (x₀, y)) ≤ dist (F (x, y')) (F (x₀, y')) + dist (F (x₀, y')) (F (x₀, y)) :=
        dist_triangle _ _ _
    _ < η / 2 + η / 2 := add_lt_add (hx y' (mem_univ _)) (hu hyy)
    _ = η := add_halves η

variable {n : ℕ}

instance : CompactSpace closedDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

/-- The normalized domain depends continuously on the domain. -/
theorem continuous_stableNormalizedDomain (hn : 2 ≤ n) :
    Continuous (fun d : PolygonDomain n ↦ stableNormalizedDomain hn d) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_induced_rng.2 (continuous_pi fun i ↦ continuous_stableNormalizedDomain_angle hn i)

theorem continuous_rotationAngle :
    Continuous (fun d : PolygonDomain n ↦ rotationAngle d) := by
  have hi (i : Fin (n + 1)) := continuous_angle (n := n) i
  unfold rotationAngle epsilon
  fun_prop

/-- **Expanded-disc comparison along the stable normalization.** -/
theorem eventually_normalizer_expand_close (hn : 2 ≤ n) (d : PolygonDomain n) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ d' in 𝓝 d,
      domainParameter hn (stableNormalizedDomain hn d') ∈
        (harmonicNormalizedSource hn (stableNormalizedDomain hn d)).transportParameters ∧
      ∀ z ∈ (stableNormalizedDomain hn d).val.surface,
        ‖expandPoint d' ((stableNormalizer hn d').invFun
            ((harmonicNormalizedSource hn (stableNormalizedDomain hn d)).discTransport
              (domainParameter hn (stableNormalizedDomain hn d')) z)) -
          expandPoint d ((stableNormalizer hn d).invFun z)‖ < η := by
  set e := stableNormalizedDomain hn d with he
  set Src := harmonicNormalizedSource hn e with hSrc
  set c₀ := harmonicNormalizedSourceCenter hn e with hc₀
  have hc₀T : c₀ ∈ Src.transportParameters := harmonicNormalizedSource_center_mem hn e
  have hpar : Tendsto (fun d' : PolygonDomain n ↦ domainParameter hn (stableNormalizedDomain hn d'))
      (𝓝 d) (𝓝 c₀) := by
    rw [hc₀, ← domainParameter_self]
    exact ((continuous_domainParameter hn).comp (continuous_stableNormalizedDomain hn)).tendsto d
  have hdom' : ∀ d' : PolygonDomain n,
      Src.domain (domainParameter hn (stableNormalizedDomain hn d')) =
        (stableNormalizedDomain hn d').val :=
    fun d' ↦ source_domain_domainParameter hn e _
  have hη4 : 0 < η / 4 := by positivity
  have hη8 : 0 < η / 8 := by positivity
  -- uniform convergence of the inverse normalizers
  obtain ⟨δ₁, hδ₁, hH⟩ := exists_eventually_uniform
    (F := fun q : PolygonDomain n × closedDisc ↦ (stableNormalizer hn q.1).invFun q.2)
    (x₀ := d) (fun y ↦ continuousAt_invNormalizer hn d y.property) hη4
  -- uniform convergence of the arguments of the puncture quotients
  have hR : ∀ j : Fin (n + 1), ∃ δ > (0 : ℝ), ∀ᶠ d' in 𝓝 d, ∀ y y' : closedDisc,
      dist y' y < δ → dist (invNormalizerRatio hn j d' y').arg
        (invNormalizerRatio hn j d y).arg < η / 8 := by
    intro j
    refine exists_eventually_uniform
      (F := fun q : PolygonDomain n × closedDisc ↦ (invNormalizerRatio hn j q.1 q.2).arg)
      (x₀ := d) (fun y ↦ ?_) hη8
    exact ContinuousAt.comp (g := arg)
      (continuousAt_arg (invNormalizerRatio_mem_slitPlane hn j d y.property))
      (continuousAt_invNormalizerRatio hn j d y.property)
  choose δR hδR hRev using hR
  have hTU := Orbit.transportUniformAt hn e hc₀T
  have hTA := Orbit.transportArgUniformAt hn e hc₀T
  have hrot : ∀ᶠ d' in 𝓝 d, |rotationAngle d' - rotationAngle d| < η / 4 := by
    have := Metric.tendsto_nhds.1 ((continuous_rotationAngle (n := n)).continuousAt (x := d)) (η / 4) hη4
    filter_upwards [this] with d' hd'
    rwa [Real.dist_eq] at hd'
  have hRall : ∀ᶠ d' in 𝓝 d, ∀ j : Fin (n + 1), ∀ y y' : closedDisc,
      dist y' y < δR j → dist (invNormalizerRatio hn j d' y').arg
        (invNormalizerRatio hn j d y).arg < η / 8 :=
    eventually_all.2 hRev
  have hTUall : ∀ᶠ d' in 𝓝 d, ∀ j : Fin (n + 1),
      ∀ w ∈ (Src.domain (domainParameter hn (stableNormalizedDomain hn d'))).surface,
        ‖Src.discTransport c₀ (Src.discTransportInverse
          (domainParameter hn (stableNormalizedDomain hn d')) w) - w‖ < δR j :=
    eventually_all.2 fun j ↦ hpar.eventually (hTU (δR j) (hδR j))
  have hTAall : ∀ᶠ d' in 𝓝 d, ∀ j : Fin (n + 1),
      ∀ w ∈ (Src.domain (domainParameter hn (stableNormalizedDomain hn d'))).surface,
        |(1 - Src.discTransport c₀ (Src.discTransportInverse
            (domainParameter hn (stableNormalizedDomain hn d')) w) / (Src.domain c₀).puncture j).arg -
          (1 - w / (Src.domain (domainParameter hn (stableNormalizedDomain hn d'))).puncture j).arg|
            < η / 8 :=
    eventually_all.2 fun j ↦ hpar.eventually (hTA j (η / 8) hη8)
  filter_upwards [hH, hRall, hTUall, hTAall, hrot,
    hpar.eventually ((harmonicNormalizedSource_isOpen hn e).mem_nhds hc₀T),
    hpar.eventually (hTU δ₁ hδ₁)] with d' hHd hRd hTUd hTAd hrotd hp' hTU₁
  refine ⟨hp', fun z hz ↦ ?_⟩
  set p' := domainParameter hn (stableNormalizedDomain hn d') with hp'def
  have hbij := Src.discTransport_bijOn hp'
  have hleft : Src.discTransportInverse p' (Src.discTransport p' z) = z :=
    Src.discTransportInverse_left hp' hz
  have hcid : Src.discTransport c₀ z = z := harmonicNormalizedSource_center_id hn e hz
  have hdom₀ : Src.domain c₀ = e.val := by
    rw [hc₀, ← domainParameter_self]
    exact source_domain_domainParameter hn e e
  set w := Src.discTransport p' z with hwdef
  have hwP : w ∈ (Src.domain p').surface := hbij.mapsTo hz
  have hw : w ∈ (stableNormalizedDomain hn d').val.surface := by
    have := hwP
    rwa [hdom' d'] at this
  have hzD : z ∈ closedDisc := hz.1
  have hwD : w ∈ closedDisc := hw.1
  have hwz : ∀ δ : ℝ, (∀ w' ∈ (Src.domain p').surface,
      ‖Src.discTransport c₀ (Src.discTransportInverse p' w') - w'‖ < δ) →
      dist (⟨w, hwD⟩ : closedDisc) ⟨z, hzD⟩ < δ := by
    intro δ hδ
    have h := hδ w hwP
    rw [hleft, hcid, norm_sub_rev] at h
    rw [Subtype.dist_eq, dist_eq_norm]
    exact h
  -- the inverse normalizers
  have h1 : ‖(stableNormalizer hn d').invFun w - (stableNormalizer hn d).invFun z‖ < η / 4 := by
    have := hHd ⟨z, hzD⟩ ⟨w, hwD⟩ (hwz δ₁ hTU₁)
    rwa [dist_eq_norm] at this
  -- the puncture arguments
  have h3 : ∀ j : Fin (n + 1),
      |(1 - (stableNormalizer hn d').invFun w / d'.puncture j).arg -
        (1 - (stableNormalizer hn d).invFun z / d.puncture j).arg| < η / 4 := by
    intro j
    have hwζ : w ≠ (stableNormalizedDomain hn d').val.puncture j := fun h ↦ hw.2 ⟨j, h.symm⟩
    have hzζ : z ≠ (stableNormalizedDomain hn d).val.puncture j := fun h ↦ hz.2 ⟨j, h.symm⟩
    have hA := arg_invNormalizer_sub hn d' j hwD hwζ
    have hB := arg_invNormalizer_sub hn d j hzD hzζ
    have hRj := hRd j ⟨z, hzD⟩ ⟨w, hwD⟩ (hwz (δR j) (hTUd j))
    have hTj := hTAd j w hwP
    rw [hleft, hcid, hdom₀, hdom' d'] at hTj
    rw [Real.dist_eq] at hRj
    have e1 : (1 - (stableNormalizer hn d').invFun w / d'.puncture j).arg =
        (invNormalizerRatio hn j d' w).arg +
          (1 - w / (stableNormalizedDomain hn d').val.puncture j).arg := by linarith
    have e2 : (1 - (stableNormalizer hn d).invFun z / d.puncture j).arg =
        (invNormalizerRatio hn j d z).arg + (1 - z / e.val.puncture j).arg := by linarith
    rw [e1, e2]
    have hsplit : (invNormalizerRatio hn j d' w).arg +
          (1 - w / (stableNormalizedDomain hn d').val.puncture j).arg -
        ((invNormalizerRatio hn j d z).arg + (1 - z / e.val.puncture j).arg) =
        ((invNormalizerRatio hn j d' w).arg - (invNormalizerRatio hn j d z).arg) -
          ((1 - z / e.val.puncture j).arg -
            (1 - w / (stableNormalizedDomain hn d').val.puncture j).arg) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans_lt ?_
    linarith
  -- the expansion estimate
  have hz1 : ‖(stableNormalizer hn d).invFun z‖ ≤ 1 := by
    have h2 : (stableNormalizer hn d).invFun z ∈ closedDisc :=
      (stableNormalizer hn d).symm.mapsTo_closed hzD
    simpa [closedDisc] using h2
  refine (Orbit.norm_expandPoint_sub_le d d' hz1).trans_lt ?_
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hsum : (∑ i, |(1 - (stableNormalizer hn d').invFun w / d'.puncture i).arg -
      (1 - (stableNormalizer hn d).invFun z / d.puncture i).arg|) / (n + 1 : ℝ) < η / 4 := by
    rw [div_lt_iff₀ hN]
    calc _ < ∑ _i : Fin (n + 1), η / 4 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h3 i
      _ = η / 4 * (n + 1) := by simp [Finset.sum_const, mul_comm]
  linarith

end JainFirst.Unconditional.Polygon.Regular
