module

public import JainFirst.Unconditional.Polygon.Recover.TransportClose
public import JainFirst.Unconditional.Polygon.Recover.ValueEndDecay
public import JainFirst.Unconditional.Polygon.Recover.PolygonDecayMembership
public import JainFirst.Unconditional.Polygon.Recover.ChartSmallness
public import JainFirst.Floer.HarmonicEndSideLabels
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry

/-!
# Recovery of nearby solutions by the native chart (package R2–R4 assembly)

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §3.1–3.3 and Appendix B
(every solution `C⁰`-close to the centre of the chart is `exp_u(ξ)` for a section `ξ` of the
chart's Banach space, small in the Banach norm); Seidel, *Fukaya categories and Picard–Lefschetz
theory*, §8i and §9 (weighted spaces with weight below the end gap; the moving domain read through
the transport of the family of domains); Robbin–Salamon 2001, Theorems A–B (end decay).

* **`SelectedNativeChart.recoversNear`**: every native chart `c` centred at a universal solution
  `s₀` recovers the nearby solutions of the same profile: for every `ε > 0`, every universal
  solution `s` near `s₀` (topology of `Cover.UniversalSolution`) with the profile of `s₀` has a
  state `ξ` of `c.model.W` (the weighted `W^{1,4}_{δ⋆}` source), `‖ξ‖ < ε`, whose transported tube
  map is `s.u` on `s.d`. Steps: (2a) `eventually_transport_incl_lt`; (2b) the value field of
  `exists_valueField_data`; (2c) `valueField_end_decay` with the end rates
  `exists_selectedEndRate` (reference and nearby polygons) and `selectedEndRate_transport`;
  (2d) `exists_polygonW1p_of_end_decay`; (2e) `SelectedLocalModel.exists_mem_region`; (R3) the exact
  zero `c.exact` and `SelectedNativeChart.exists_norm_le_of_zero`.
* `selectedNativeCharts_of_parity` and **`selectedLocalCoverage_of_nativeParity`**: local coverage
  `Cover.SelectedLocalCoverage G φ` with the centre parity of every native chart as the ONLY
  remaining named hypothesis (INTERMEDIATE: parity is package C3 of another agent).
-/

public noncomputable section

open Filter Function Manifold Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Centre
  JainFirst.Unconditional.Polygon.Cover JainFirst.Unconditional.Polygon.Capping

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "incl" => sphereProductInclusion (Dart E)
local notation "Iₛ" => sphereProductModel (Dart E)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

private theorem exists_polygon_of_eq'' (a : Λ) {d d' : PolygonDomain n} (hd : d' = d)
    {e e' : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)} (he : e = e')
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e) :
    ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d')
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e', w.toFun = u.toFun := by
  subst hd
  subst he
  exact ⟨u, rfl⟩

include hn in
/-- The sides of the end charts of the selected geometry. -/
theorem selected_endChart_sides (a : Λ) (d : PolygonDomain n) (i : Fin (n + 1)) :
    ∃ side : Bool → Fin (n + 1), ∀ b s,
      (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (decide (i = 0)) →
      (((selectedGeometry G φ a).polygonData n X d).endChart i).toFun
        (s, if b then 1 else 0) ∈ d.side (side b) := by
  have hChart : ((selectedGeometry G φ a).polygonData n X d).endChart i =
      ((blockFloerGeometry (selectedPair G φ) (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) (selectedDegree G φ)).polygonData
          n X d).endChart i := by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  refine ⟨fun b ↦ if b then (if i = 0 then i else finRotate (n + 1) i)
    else (if i = 0 then finRotate (n + 1) i else i), fun b s hs ↦ ?_⟩
  have hs0 : (s, (0 : ℝ)) ∈ endHalfStrip (decide (i = 0)) := by
    refine ⟨?_, by simp⟩
    cases b <;> exact hs.1
  have h := blockFloerGeometry_chart_boundarySides (selectedPair G φ)
    (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E))
    (selectedDegree G φ) hn X d i hs0
  rw [hChart]
  cases b
  · simpa using h.1
  · simpa using h.2

/-- **Recovery by the native chart.** Every native chart centred at a universal solution recovers
every nearby universal solution of the same profile by a small state of its own weighted source. -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.recoversNear
    {s₀ : UniversalSolution G φ hn X} (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) :
    c.RecoversNear := by
  classical
  intro ε hε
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
  -- the smallness and region constants
  obtain ⟨K₃, hK₃, ρ₃, hρ₃, hsmall₃⟩ := c.exists_norm_le_of_zero
  obtain ⟨εR, hεR, hregion⟩ := M.exists_mem_region
  set δ₀ := min (min ρ₃ εR) c.valueRadius with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (lt_min hρ₃ hεR) c.valueRadius_pos
  set θ := min (δ₀ / 2) (ε / (4 * K₃)) with hθ
  have hθpos : 0 < θ := lt_min (half_pos hδ₀pos) (by positivity)
  obtain ⟨εQ, hεQ, -, hQsmall⟩ := exists_small_of_continuousOn Q hU hρ hQ.continuousOn hK hKU
    (fun q hq ↦ by obtain ⟨p, rfl⟩ := hq; exact hZero p) (half_pos hθpos)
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
  have hpar : Tendsto (fun s : UniversalSolution G φ hn X ↦ domainParameter hn s.d) (𝓝 s₀)
      (𝓝 p₀) := by
    rw [hp₀, ← domainParameter_self]
    exact ((continuous_domainParameter hn).comp
      (UniversalSolution.continuous_d (G := G) (φ := φ) (hn := hn) (X := X))).tendsto s₀
  have ha : ∀ᶠ s in 𝓝 s₀, dist s.a s₀.a < θ :=
    (UniversalSolution.continuous_a (G := G) (φ := φ) (hn := hn) (X := X)).continuousAt.eventually_mem
      (ball_mem_nhds _ hθpos)
  have hp : ∀ᶠ s in 𝓝 s₀, dist (domainParameter hn s.d) p₀ < θ :=
    hpar.eventually (ball_mem_nhds _ hθpos)
  filter_upwards [eventually_transport_incl_lt s₀ (lt_min hεv hεQ), ha, hp] with s hs has hps hprof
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
  have hcloseV : ∀ y ∈ s₀.d.val.surface, ‖incl (f y) - incl (s₀.u.toFun y)‖ < εv :=
    fun y hy ↦ (hclose y hy).trans_le (min_le_left _ _)
  obtain ⟨hvs, hvtube, hvplanes⟩ := hvf f hf hcloseV
  set v : ℂ → Dart E → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ Q (M.A.features y, incl (f y) - incl (s₀.u.toFun y)) with hv
  -- the chords of `s` are those of `s₀`
  have hc : ChartCentredAt c.toUniversalChart s₀ := c.toUniversalChart_centredAt
  obtain ⟨hx, hz⟩ := chords_of_profile c.toUniversalChart s₀ s hc hprof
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
  have hreadsmall : ‖M.T.read ξ‖ ≤ θ / 2 := by
    refine (BoundedContinuousFunction.norm_le (half_pos hθpos).le).2 fun y ↦ ?_
    rw [hread y.val y.property]
    exact (hQsmall _ (M.A.features_range_subset ⟨_, rfl⟩) _
      ((hclose y.val y.property).trans_le (min_le_right _ _))).le
  have hps' : ‖p - p₀‖ < θ := by rw [← dist_eq_norm]; exact hps
  have hθδ : θ ≤ δ₀ / 2 := min_le_left _ _
  have hsum : ‖(ξ, p).2 - p₀‖ + ‖M.T.read (ξ, p).1‖ < δ₀ := by
    simp only
    linarith
  have hreg : (ξ, p) ∈ M.region :=
    hregion (ξ, p) (hsum.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hval : ‖M.T.read ξ‖ < c.valueRadius := by
    have : δ₀ ≤ c.valueRadius := min_le_right _ _
    linarith
  -- the exact zero at the nearby seed
  obtain ⟨w, hw⟩ := exists_polygon_of_eq'' (G := G) (φ := φ) (X := X) s.a hdom rfl s.u
  have hzero : M.sectionMap (s.a, (ξ, p)) = 0 := by
    refine c.exact (ξ, p) hreg hval s.a _ w ?_
    intro y hy
    rw [hw]
    exact (hEq (hdom ▸ hy)).symm
  -- smallness in the weighted norm
  have hnorm := hsmall₃ s.a (ξ, p) hzero (hsum.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨ξ, ?_, hEq⟩
  have ha' : ‖s.a - s₀.a‖ < θ := by rw [← dist_eq_norm]; exact has
  have hθε : θ ≤ ε / (4 * K₃) := min_le_right _ _
  have h3 : ‖M.T.read ξ‖ + ‖p - p₀‖ + ‖s.a - s₀.a‖ < 3 * θ := by linarith
  have h4 : K₃ * (3 * θ) ≤ 3 * ε / 4 := by
    have := mul_le_mul_of_nonneg_left hθε hK₃.le
    rw [show K₃ * (ε / (4 * K₃)) = ε / 4 by field_simp] at this
    linarith
  calc ‖ξ‖ ≤ K₃ * (‖M.T.read ξ‖ + ‖p - p₀‖ + ‖s.a - s₀.a‖) := hnorm
    _ < K₃ * (3 * θ) := mul_lt_mul_of_pos_left h3 hK₃
    _ ≤ 3 * ε / 4 := h4
    _ < ε := by linarith

variable (G φ)

/-- **Native charts from the centre parity alone**: recovery holds for every native chart
(`SelectedNativeChart.recoversNear`). INTERMEDIATE: the centre parity is the remaining hypothesis. -/
theorem selectedNativeCharts_of_parity
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) :
    SelectedNativeCharts G φ :=
  selectedNativeCharts_of_forall G φ hpar fun _ _ _ _ c ↦ c.recoversNear

/-- **Local coverage with the centre parity as the only remaining hypothesis.** -/
theorem selectedLocalCoverage_of_nativeParity
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) :
    SelectedLocalCoverage G φ :=
  selectedLocalCoverage_of_nativeCharts G φ (selectedNativeCharts_of_parity G φ hpar)

/-- **Universal coverage with the centre parity as the only remaining hypothesis.** -/
theorem selectedUniversalCoverage_of_nativeParity
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) :
    SelectedUniversalCoverage G φ :=
  selectedUniversalCoverage_of_nativeCharts G φ (selectedNativeCharts_of_parity G φ hpar)

end JainFirst.Unconditional.Polygon.Recover
