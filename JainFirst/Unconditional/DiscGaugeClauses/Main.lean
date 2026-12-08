module

public import JainFirst.Unconditional.DiscGaugeClauses.Collapse
public import JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.UnaryStripPerturbations

/-!
# Gauge clauses of minimal-disc building convergence: the theorem

Blueprint action `ordinary-low-dimensional-compactification--disc-gauge-clauses`.

A minimal-disc building of a native geometry `D` is a valid two-vertex building
`⟨1, comp, parent, link⟩` whose root `comp 0 = .main 1 X x z d′ w` is a unary main component with
the ends `x`, `z` of the sequence, whose child `comp 1 = .disc l δ` is a holomorphic disc, and whose
only link is a node `link 0 = .node q 1`: the flag `q` on the root, the point `1` on the disc.

`gaugeClauses_discBuilding`: for EVERY such building with `q = unaryFullStripChart d′ (s, t₀)`,
`t₀ ∈ {0, 1}`, every sequence `u` of configurations with the same ends, every real sequence `c`, and
all `σ`, `ε > 0` with `ε → 0` and `σ - c → s`, the gauges `discBuildingGauges u d′ c σ t₀ ε`
(`levelGauge (u m).val.1 d′ (c m)` at the root, `boundaryWindowGauge (u m).val.1 (σ m)
((2 * t₀ - 1 : ℝ) : ℂ) (ε m)` at the disc) satisfy `GaugeClauses`: the domain, node-collapse, landing,
breaking-collapse (vacuous: the only link is a node), external-end and side clauses of
`ParametrizedConverges`.

No hypothesis on the maps of `u` or of the building enters. The label of the disc is not assumed:
validity of the node forces it to be the label of the side of strip time `t₀` of `d′`
(`exists_side_of_valid`, `sideLabels_of_valid`).

* `gaugeClauses_discBuilding_of_mem_side`: the same with the node flag an arbitrary point `q` of a
  side of `d′`, of strip coordinate `(s, t₀)`.
* `gaugeClauses_discBuilding_of_centres`: the same with the centre hypothesis in the literal form of
  the record: the window centres (`windowCentre`), read in the strip coordinates of `d_m`, differ
  from `c_m` by a sequence converging to the strip coordinate of `q`.
* `gaugeClauses_unaryDiscBuilding`: the recorded case `X = ![l₀, l₁]`, inputs `unaryInputs D l₀ l₁ z`,
  output `z`; `unaryDiscBuilding_label`: the disc lies on `l₀` if `t₀ = 0` and on `l₁` if `t₀ = 1`.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscGaugeClauses

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscWindowData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Strip times of points on sides -/

/-- A point of the punctured disc of `d` with the strip time of a point of the side `i` of `d′` lies
on the side `i` of `d`. -/
theorem mem_side_of_unaryTime_eq {d d' : PolygonDomain 1} {y y' : ℂ} {i : Fin 2}
    (hy : y ∈ d.surface) (hy' : y' ∈ d'.side i) (ht : unaryTime d y = unaryTime d' y') :
    y ∈ d.side i := by
  have hc : unaryFullStripChart d ((unaryStripCoordinate d y).1, unaryTime d y) = y :=
    unaryStripChart_coordinate d hy
  rw [← hc, ht]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [unaryTime_onSide_zero d' hy']
    exact (unaryFullStripChart_sides d _).2
  · rw [unaryTime_onSide_one d' hy']
    exact (unaryFullStripChart_sides d _).1

/-- The strip time of the boundary point `unaryFullStripChart d (s, t₀)` is `t₀`. -/
theorem unaryTime_chart_boundaryTime (d : PolygonDomain 1) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (s : ℝ) : unaryTime d (unaryFullStripChart d (s, t₀)) = t₀ := by
  rw [unaryTime_fullStripChart d (mem_closedStrip_boundaryTime ht₀ s)]

/-! ### The windows on the boundary circle of the disc -/

/-- Boundary points of the disc have real upper half-plane coordinates. -/
theorem discToUpper_im_of_mem_discBoundary {z : ℂ} (hz : z ∈ discBoundary) :
    (discToUpper z).im = 0 := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    have h := mem_sphere_zero_iff_norm.1 hz
    have h2 : ‖z‖ ^ 2 = 1 := by rw [h]; norm_num
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  rw [discToUpper, mul_div_assoc, Complex.I_mul_im, Complex.div_re, ← add_div]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  rw [div_eq_zero_iff]
  left
  linear_combination (-1 : ℝ) * hn

/-- At a boundary point of the disc where the rescaled coordinate is small, the window time is the
boundary time `t₀`. -/
theorem windowTime_of_mem_discBoundary {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) {ε : ℝ} {z : ℂ}
    (hz : z ∈ discBoundary) (hsmall : ‖(ε : ℂ) * discToUpper z‖ < 1) :
    windowTime ((2 * t₀ - 1 : ℝ) : ℂ) (ε, z) = t₀ := by
  obtain ⟨hc1, -, hct, -⟩ := centre_spec ht₀
  set κ : ℝ := 2 * t₀ - 1 with hκ
  have hκ2 : (κ : ℂ) * (κ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    rcases ht₀ with rfl | rfl <;> norm_num [hκ]
  have hκabs : |κ| = 1 := by rwa [Complex.norm_real, Real.norm_eq_abs] at hc1
  set r : ℝ := (discToUpper z).re with hr
  have hζ : discToUpper z = (r : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, discToUpper_im_of_mem_discBoundary hz])
  have hεr : |ε * r| < 1 := by
    rwa [hζ, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hsmall
  have ha : 0 < 1 + κ * (ε * r) := by
    have h : |κ * (ε * r)| < 1 := by rw [abs_mul, hκabs, one_mul]; exact hεr
    linarith [neg_abs_le (κ * (ε * r))]
  have heq : (κ : ℂ) + (ε : ℂ) * discToUpper z = ((1 + κ * (ε * r) : ℝ) : ℂ) * (κ : ℂ) := by
    rw [hζ]
    push_cast
    linear_combination (-((ε : ℂ) * (r : ℂ))) * hκ2
  change upperTime ((κ : ℂ) + (ε : ℂ) * discToUpper z) = t₀
  rw [heq, upperTime_real_mul ha, hct]

/-- A compact set of the plane not containing `1` keeps a positive distance from `1`. -/
theorem exists_margin_one {K : Set ℂ} (hK : IsCompact K) (h1 : (1 : ℂ) ∉ K) :
    ∃ δ > 0, ∀ z ∈ K, δ < ‖z - 1‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 1 h1
  refine ⟨δ / 2, half_pos hδ, fun z hz ↦ ?_⟩
  by_contra hle
  have hle' := not_lt.1 hle
  exact hball (mem_ball.2 (by rw [dist_eq_norm]; linarith)) hz

/-- On a compact subset of the closed disc off `1`, eventually the rescaled upper half-plane
coordinates are smaller than `1`. -/
theorem eventually_windowSmall {K : Set ℂ} (hK : IsCompact K) (hK1 : K ⊆ closedDisc \ {1})
    {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ m in atTop, ∀ z ∈ K, ‖(ε m : ℂ) * discToUpper z‖ < 1 := by
  obtain ⟨δ, hδ, hδK⟩ := exists_margin_one hK (fun h ↦ (hK1 h).2 rfl)
  filter_upwards [hε0.eventually (gt_mem_nhds (half_pos hδ))] with m hm z hz
  have hbound := norm_discToUpper_le (hK1 hz).1 hδ (hδK z hz)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε m)]
  calc ε m * ‖discToUpper z‖ ≤ ε m * (2 / δ) := by gcongr; exact (hε m).le
    _ < δ / 2 * (2 / δ) := by gcongr
    _ = 1 := by field_simp

/-- On a compact subset of the closed disc off `1`, eventually every window sends every point into
the punctured disc of the domain, with pulled-back strip time `windowTime`. -/
theorem eventually_boundaryWindow_regular (dseq : ℕ → PolygonDomain 1) (σ ε : ℕ → ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0)) {K : Set ℂ}
    (hK : IsCompact K) (hK1 : K ⊆ closedDisc \ {1}) :
    ∀ᶠ m in atTop, ∀ z ∈ K,
      (‖(ε m : ℂ) * discToUpper z‖ < 1 ∧
      boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m) (z : OnePoint ℂ) ∈
          (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (dseq m).surface) ∧
        pulledTime (dseq m) (boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)) z =
          windowTime ((2 * t₀ - 1 : ℝ) : ℂ) (ε m, z) := by
  obtain ⟨hc1, hcim, -, -⟩ := centre_spec ht₀
  filter_upwards [eventually_windowSmall hK hK1 hε hε0] with m hm z hz
  have hreg := boundaryWindow_regular (dseq m) (σ m) hcim (hε m) (hK1 hz).1 (hK1 hz).2 fun h0 ↦ by
    have heq : (ε m : ℂ) * discToUpper z = -((2 * t₀ - 1 : ℝ) : ℂ) := by linear_combination h0
    have h := hm z hz
    rw [heq, norm_neg, hc1] at h
    exact lt_irrefl _ h
  exact ⟨⟨hm z hz, hreg.1⟩, hreg.2⟩

/-- **The side clause of the windows.** On a compact subset of the boundary circle of the disc off
`1`, eventually every window lands on the side `i` of the domain, for any side `i` of strip time
`t₀` of any unary domain `d′`. -/
theorem eventually_boundaryWindow_mem_side (dseq : ℕ → PolygonDomain 1) (σ ε : ℕ → ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0)) {K : Set ℂ}
    (hK : IsCompact K) (hK1 : K ⊆ closedDisc \ {1}) (hKb : K ⊆ discBoundary)
    {d' : PolygonDomain 1} {y' : ℂ} {i : Fin 2} (hy' : y' ∈ d'.side i)
    (ht : unaryTime d' y' = t₀) :
    ∀ᶠ m in atTop, ∀ z ∈ K,
      affineRead (boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)) z ∈
        (dseq m).side i := by
  filter_upwards [eventually_boundaryWindow_regular dseq σ ε ht₀ hε hε0 hK hK1] with m hm z hz
  obtain ⟨⟨hsmall, ⟨y, hy, hyz⟩⟩, htime⟩ := hm z hz
  have hread : affineRead (boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)) z = y := by
    unfold affineRead
    rw [← hyz]
    rfl
  rw [hread]
  refine mem_side_of_unaryTime_eq hy hy' ?_
  have h := htime
  rw [pulledTime, hread, windowTime_of_mem_discBoundary ht₀ (hKb hz) hsmall] at h
  rw [h, ht]

/-! ### The building -/

section Building

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {X : Fin 2 → O} {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last 1))} {d' : PolygonDomain 1}
  {w : FilledPolygon (D.expand 1 X d') (L ∘ FloerGeometry.sideLabels X) (D.endPaths X x z)}
  {l : O} {δ : HolomorphicDisc I (L l) (J l)}
  {comp : Fin 2 → BuildingComponent D J} {parent : Fin 1 → Fin 2} {link : Fin 1 → BuildingLink}

/-- Validity forces the parent of the only edge to be the root. -/
theorem parent_eq_zero_of_valid
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J) : parent 0 = 0 := by
  obtain ⟨hpar, -⟩ := hvalid
  have h : parent 0 < (0 : Fin 1).succ := hpar 0
  rw [Fin.lt_def] at h
  exact Fin.ext (by simp only [Fin.val_succ, Fin.val_zero] at h ⊢; omega)

/-- **The label of the disc is forced by validity**: the root flag lies on a side of `d′` whose
label is the label `l` of the disc. -/
theorem exists_side_of_valid
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp0 : comp 0 = .main 1 X x z d' w) (hcomp1 : comp 1 = .disc l δ) {P : ℂ}
    (hlink : link 0 = .node (P : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) :
    ∃ i, FloerGeometry.sideLabels X i = l ∧ P ∈ d'.side i := by
  have hpar := parent_eq_zero_of_valid hvalid
  obtain ⟨-, hnode, -⟩ := hvalid
  have h := hnode 0
  dsimp only at h
  rw [hlink] at h
  dsimp only at h
  rw [hpar, hcomp0, show (0 : Fin 1).succ = 1 from rfl, hcomp1] at h
  obtain ⟨-, -, -, hiff, hside, -⟩ := h
  have hb : ((1 : ℂ) : OnePoint ℂ) ∈ (BuildingComponent.disc l δ : BuildingComponent D J).boundary D J :=
    ⟨1, by simp [Floer.discBoundary], rfl⟩
  obtain ⟨a, hPa, h1a⟩ := hside (hiff.2 hb)
  have hal : a = l := by
    by_contra hne
    simp [BuildingComponent.side, hne] at h1a
  subst hal
  obtain ⟨P', ⟨i, hi, hP'⟩, hPP'⟩ := hPa
  obtain rfl : P' = P := OnePoint.coe_injective hPP'
  exact ⟨i, hi, hP'⟩

/-- **The disc lies on the label of the side of strip time `t₀`.** -/
theorem sideLabels_of_valid
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp0 : comp 0 = .main 1 X x z d' w) (hcomp1 : comp 1 = .disc l δ) {s t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hlink : link 0 = .node (unaryFullStripChart d' (s, t₀) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) :
    (t₀ = 0 → FloerGeometry.sideLabels X 1 = l) ∧ (t₀ = 1 → FloerGeometry.sideLabels X 0 = l) := by
  obtain ⟨i, hi, hP⟩ := exists_side_of_valid hvalid hcomp0 hcomp1 hlink
  have ht := unaryTime_chart_boundaryTime d' ht₀ s
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [unaryTime_onSide_zero d' hP] at ht
    exact ⟨fun h ↦ absurd (ht.trans h) one_ne_zero, fun _ ↦ hi⟩
  · rw [unaryTime_onSide_one d' hP] at ht
    exact ⟨fun _ ↦ hi, fun h ↦ absurd (ht.trans h) zero_ne_one⟩

/-- The building locus of the root: the punctured disc of `d′` minus the node flag. -/
theorem buildingLocus_discBuilding_zero
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp0 : comp 0 = .main 1 X x z d' w) {p q : OnePoint ℂ} (hlink : link 0 = .node p q) :
    buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 =
      ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' d'.surface) \ {p} := by
  have hpar := parent_eq_zero_of_valid hvalid
  ext v
  constructor
  · rintro ⟨hv, hn⟩
    refine ⟨?_, (hn 0 p q hlink).1 hpar⟩
    change v ∈ (comp 0).source D J at hv
    rwa [hcomp0] at hv
  · rintro ⟨hv, hne⟩
    refine ⟨?_, fun e p' q' he ↦ ?_⟩
    · change v ∈ (comp 0).source D J
      rwa [hcomp0]
    · obtain rfl : e = 0 := Subsingleton.elim _ _
      change link 0 = _ at he
      rw [hlink] at he
      obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj he
      exact ⟨fun _ ↦ hne, fun h ↦ absurd h (Fin.succ_ne_zero _)⟩

/-- The building locus of the disc vertex: the closed disc minus the node flag. -/
theorem buildingLocus_discBuilding_one
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp1 : comp 1 = .disc l δ) {p q : OnePoint ℂ} (hlink : link 0 = .node p q) :
    buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 =
      ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc) \ {q} := by
  have hpar := parent_eq_zero_of_valid hvalid
  ext v
  constructor
  · rintro ⟨hv, hn⟩
    refine ⟨?_, (hn 0 p q hlink).2 rfl⟩
    change v ∈ (comp 1).source D J at hv
    rwa [hcomp1] at hv
  · rintro ⟨hv, hne⟩
    refine ⟨?_, fun e p' q' he ↦ ?_⟩
    · change v ∈ (comp 1).source D J
      rwa [hcomp1]
    · obtain rfl : e = 0 := Subsingleton.elim _ _
      change link 0 = _ at he
      rw [hlink] at he
      obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj he
      refine ⟨fun h ↦ ?_, fun _ ↦ hne⟩
      change parent 0 = 1 at h
      rw [hpar] at h
      exact absurd h (by decide)

/-- The smooth locus of the root: the punctured disc of `d′` minus the node flag. -/
theorem smoothBuildingLocus_discBuilding_zero
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp0 : comp 0 = .main 1 X x z d' w) {p q : OnePoint ℂ} (hlink : link 0 = .node p q) :
    smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 =
      {v : ℂ | v ∈ d'.surface ∧ (v : OnePoint ℂ) ≠ p} := by
  ext v
  have h : (v : OnePoint ℂ) ∈ buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 ↔
      (v : OnePoint ℂ) ∈ ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' d'.surface) \ {p} := by
    rw [buildingLocus_discBuilding_zero hvalid hcomp0 hlink]
  refine h.trans ⟨fun ⟨⟨v', hv', hvv'⟩, hne⟩ ↦ ⟨OnePoint.coe_injective hvv' ▸ hv', hne⟩,
    fun ⟨hv, hne⟩ ↦ ⟨⟨v, hv, rfl⟩, hne⟩⟩

/-- The smooth locus of the disc vertex: the closed disc minus the node flag. -/
theorem smoothBuildingLocus_discBuilding_one
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (hcomp1 : comp 1 = .disc l δ) {p q : OnePoint ℂ} (hlink : link 0 = .node p q) :
    smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 =
      {v : ℂ | v ∈ closedDisc ∧ (v : OnePoint ℂ) ≠ q} := by
  ext v
  have h : (v : OnePoint ℂ) ∈ buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 ↔
      (v : OnePoint ℂ) ∈ ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc) \ {q} := by
    rw [buildingLocus_discBuilding_one hvalid hcomp1 hlink]
  refine h.trans ⟨fun ⟨⟨v', hv', hvv'⟩, hne⟩ ↦ ⟨OnePoint.coe_injective hvv' ▸ hv', hne⟩,
    fun ⟨hv, hne⟩ ↦ ⟨⟨v, hv, rfl⟩, hne⟩⟩

/-- A point of a side of a unary domain has strip time `0` or `1`. -/
theorem unaryTime_mem_boundaryTimes {d : PolygonDomain 1} {q : ℂ} {j : Fin 2} (hq : q ∈ d.side j) :
    unaryTime d q = 0 ∨ unaryTime d q = 1 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · exact Or.inr (unaryTime_onSide_zero d hq)
  · exact Or.inl (unaryTime_onSide_one d hq)

/-! ### The gauge clauses -/

/-- **Gauge clauses of minimal-disc building convergence.** For every native geometry `D`, every
sequence `u` of unary configurations of `D` with ends `x`, `z`, and every valid building of `D` with
two components, a unary main root `comp 0 = .main 1 X x z d′ w` (with the ends of the sequence) and a
disc child `comp 1 = .disc l δ`, linked by one node `link 0` whose flags are the boundary point
`unaryFullStripChart d′ (s, t₀)` (`t₀ ∈ {0, 1}`) of the root and the point `1` of the disc: for every
real sequence `c` and all `σ`, `ε` with `ε m > 0`, `ε → 0` and `σ - c → s`, the gauges
`levelGauge (u m).val.1 d′ (c m)` at the root and
`boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)` at the disc vertex satisfy the
domain, node-collapse, landing, breaking-collapse, external-end and side clauses of
`ParametrizedConverges`. -/
theorem gaugeClauses_discBuilding (u : ℕ → D.Configurations X x z)
    (hcomp0 : comp 0 = .main 1 X x z d' w) (hcomp1 : comp 1 = .disc l δ) {s t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hlink : link 0 = .node (unaryFullStripChart d' (s, t₀) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (c σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    GaugeClauses D J X x z u ⟨⟨1, comp, parent, link⟩, hvalid⟩
      (discBuildingGauges u d' c σ t₀ ε) := by
  have hpar : parent 0 = 0 := parent_eq_zero_of_valid hvalid
  obtain ⟨i, hil, hiP⟩ := exists_side_of_valid hvalid hcomp0 hcomp1 hlink
  have hloc0 := buildingLocus_discBuilding_zero hvalid hcomp0 hlink
  have hloc1 := buildingLocus_discBuilding_one hvalid hcomp1 hlink
  have hsm0 := smoothBuildingLocus_discBuilding_zero hvalid hcomp0 hlink
  have hsm1 := smoothBuildingLocus_discBuilding_one hvalid hcomp1 hlink
  -- On the disc vertex the smooth locus lies in the closed disc minus `1`.
  have hsm1' : smoothBuildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 ⊆ closedDisc \ {1} := by
    rw [hsm1]
    exact fun v hv ↦ ⟨hv.1, fun h ↦ hv.2 (by rw [mem_singleton_iff.1 h])⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Domain clause.
    refine Fin.forall_fin_two.2 ⟨fun K _ hK ↦ ?_, fun K hK hKL ↦ ?_⟩
    · rw [hloc0] at hK
      exact Eventually.of_forall fun m ↦
        (levelGauge_mapsTo_surface _ _ _).mono_left (hK.trans sdiff_subset)
    · rw [hloc1] at hKL
      have hsub : K ⊆ range ((↑) : ℂ → OnePoint ℂ) := fun v hv ↦ by
        obtain ⟨v', -, rfl⟩ := (hKL hv).1
        exact ⟨v', rfl⟩
      have hK₀ : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' K) :=
        (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hsub).2 hK
      have hK₁ : ((↑) : ℂ → OnePoint ℂ) ⁻¹' K ⊆ closedDisc \ {1} := fun v hv ↦ by
        obtain ⟨⟨v', hv', hvv'⟩, hne⟩ := hKL hv
        obtain rfl := OnePoint.coe_injective hvv'
        exact ⟨hv', fun h ↦ hne (by rw [mem_singleton_iff.1 h]; exact mem_singleton _)⟩
      filter_upwards [eventually_boundaryWindow_regular (fun m ↦ (u m).val.1) σ ε ht₀ hε hε0 hK₀
        hK₁] with m hm v hv
      obtain ⟨v', rfl⟩ := hsub hv
      exact (hm v' hv).1.2
  · -- Node-collapse clause.
    intro e p q he
    obtain rfl : e = 0 := Subsingleton.elim _ _
    change link 0 = _ at he
    rw [hlink] at he
    obtain ⟨rfl, rfl⟩ := BuildingLink.node.inj he
    intro K hK hKq
    refine ⟨fun U hU ↦ ?_, fun K' hK' hK'p U' hU' ↦ ?_⟩
    · change ∀ᶠ m in atTop, MapsTo ((discBuildingGauges u d' c σ t₀ ε (parent 0) m).symm ∘
        discBuildingGauges u d' c σ t₀ ε 1 m) K U
      rw [hpar]
      exact collapses_levelGauge_symm_boundaryWindowGauge_chart (fun m ↦ (u m).val.1) d' ht₀ hε hε0
        hs K hK hKq U hU
    · change ∀ᶠ m in atTop, MapsTo ((discBuildingGauges u d' c σ t₀ ε 1 m).symm ∘
        discBuildingGauges u d' c σ t₀ ε (parent 0) m) K' U'
      rw [hpar]
      exact collapses_boundaryWindowGauge_symm_levelGauge_chart (fun m ↦ (u m).val.1) d' ht₀ hε hε0
        hs K' hK' hK'p U' hU'
  · -- Landing clause.
    refine Fin.forall_fin_two.2 ⟨fun K _ hK ↦ ?_, fun K hK hKS ↦ ?_⟩
    · rw [hsm0] at hK
      exact Eventually.of_forall fun m v hv ↦
        levelGauge_mapsTo_surface _ _ _ ⟨v, (hK hv).1, rfl⟩
    · filter_upwards [eventually_boundaryWindow_regular (fun m ↦ (u m).val.1) σ ε ht₀ hε hε0 hK
        (hKS.trans hsm1')] with m hm v hv
      exact (hm v hv).1.2
  · -- Breaking-collapse clause: the only link is a node.
    intro e i' j' he
    obtain rfl : e = 0 := Subsingleton.elim _ _
    change link 0 = _ at he
    rw [hlink] at he
    exact absurd he BuildingLink.noConfusion
  · -- External-end clause.
    refine ⟨fun i' ↦ (0, i'.val), ?_, ?_, ?_, ?_, rfl⟩
    · intro i₁ i₂ h
      exact Fin.ext (congrArg Prod.snd h)
    · intro i'
      change ((comp 0).ends D J)[i'.val]? = some (D.endPaths X x z i')
      rw [hcomp0]
      change (List.ofFn (D.endPaths X x z))[i'.val]? = _
      fin_cases i' <;> rfl
    · refine Fin.forall_fin_two.2 ⟨fun k chord hch _ ↦ ?_, fun k chord hch _ ↦ ?_⟩
      · change ((comp 0).ends D J)[k]? = some chord at hch
        rw [hcomp0] at hch
        change (List.ofFn (D.endPaths X x z))[k]? = some chord at hch
        obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hch
        rw [List.length_ofFn] at hk
        exact ⟨⟨k, hk⟩, rfl⟩
      · change ((comp 1).ends D J)[k]? = some chord at hch
        rw [hcomp1] at hch
        change ([] : List C(ChordInterval, M))[k]? = some chord at hch
        simp at hch
    · intro i' q hq
      change (comp 0).endPoint D J i'.val = some q at hq
      rw [hcomp0] at hq
      change (if h : i'.val < 1 + 1 then some (d'.puncture ⟨i'.val, h⟩ : OnePoint ℂ) else none) =
        some q at hq
      rw [dite_eq_left i'.isLt, Option.some_inj, Fin.eta] at hq
      subst hq
      refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (levelGauge_symm_puncture _ _ _ i').symm
  · -- Side clause.
    refine Fin.forall_fin_two.2 ⟨fun a K _ hK hside ↦ ?_, fun a K hK hKS hside ↦ ?_⟩
    · rw [hsm0] at hK
      refine Eventually.of_forall fun m v hv ↦ ?_
      have h := hside v hv
      change (v : OnePoint ℂ) ∈ (comp 0).side D J a at h
      rw [hcomp0] at h
      obtain ⟨v', ⟨j, hj, hv'j⟩, hvv'⟩ := h
      obtain rfl : v' = v := OnePoint.coe_injective hvv'
      exact ⟨j, hj, affineRead_levelGauge_side _ _ _ hv'j⟩
    · by_cases hal : a = l
      · subst hal
        have hKb : K ⊆ discBoundary := fun v hv ↦ by
          have h := hside v hv
          change (v : OnePoint ℂ) ∈ (comp 1).side D J a at h
          rw [hcomp1] at h
          simp only [BuildingComponent.side] at h
          obtain ⟨v', hv', hvv'⟩ := h
          rwa [← OnePoint.coe_injective hvv']
        filter_upwards [eventually_boundaryWindow_mem_side (fun m ↦ (u m).val.1) σ ε ht₀ hε hε0 hK
          (hKS.trans hsm1') hKb hiP (unaryTime_chart_boundaryTime d' ht₀ s)] with m hm v hv
        exact ⟨i, hil, hm v hv⟩
      · refine Eventually.of_forall fun m v hv ↦ ?_
        have h := hside v hv
        change (v : OnePoint ℂ) ∈ (comp 1).side D J a at h
        rw [hcomp1] at h
        simp [BuildingComponent.side, hal] at h

/-- **Second form: the node flag is an arbitrary point `q` of a side of `d′`**, of strip coordinate
`(s, t₀)` in `d′` (so `t₀` is the strip time of that side and `s = (unaryStripCoordinate d′ q).1`). -/
theorem gaugeClauses_discBuilding_of_mem_side (u : ℕ → D.Configurations X x z)
    (hcomp0 : comp 0 = .main 1 X x z d' w) (hcomp1 : comp 1 = .disc l δ) {q : ℂ} {j : Fin 2}
    (hq : q ∈ d'.side j) {s t₀ : ℝ} (hst : unaryStripCoordinate d' q = (s, t₀))
    (hlink : link 0 = .node (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (c σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    GaugeClauses D J X x z u ⟨⟨1, comp, parent, link⟩, hvalid⟩
      (discBuildingGauges u d' c σ t₀ ε) := by
  have ht : unaryTime d' q = t₀ := by
    change (unaryStripCoordinate d' q).2 = t₀
    rw [hst]
  have ht₀ : t₀ = 0 ∨ t₀ = 1 := ht ▸ unaryTime_mem_boundaryTimes hq
  have hqc : unaryFullStripChart d' (s, t₀) = q := by
    rw [← hst]
    exact unaryStripChart_coordinate d' (d'.side_subset_surface j hq)
  rw [← hqc] at hlink
  exact gaugeClauses_discBuilding u hcomp0 hcomp1 ht₀ hlink hvalid c σ ε hε hε0 hs

/-- **The record's centre hypothesis, literally.** The node flag is a point `q` of a side of `d′`,
`t₀` is its strip time, and the centres of the windows
`boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)` (`windowCentre`, the image of the
disc point `-1`), read in the strip coordinates of `(u m).val.1`, differ from `c m` by a sequence
converging to the strip coordinate of `q`: the gauge clauses hold. -/
theorem gaugeClauses_discBuilding_of_centres (u : ℕ → D.Configurations X x z)
    (hcomp0 : comp 0 = .main 1 X x z d' w) (hcomp1 : comp 1 = .disc l δ) {q : ℂ} {j : Fin 2}
    (hq : q ∈ d'.side j) {t₀ : ℝ} (ht : unaryTime d' q = t₀)
    (hlink : link 0 = .node (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (c σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hcentre : Tendsto (fun m ↦ unaryStripCoordinate (u m).val.1
        (windowCentre (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)) - (c m, 0)) atTop
        (𝓝 (unaryStripCoordinate d' q))) :
    GaugeClauses D J X x z u ⟨⟨1, comp, parent, link⟩, hvalid⟩
      (discBuildingGauges u d' c σ t₀ ε) := by
  have hst : unaryStripCoordinate d' q = ((unaryStripCoordinate d' q).1, t₀) := Prod.ext rfl ht
  have ht₀ : t₀ = 0 ∨ t₀ = 1 := ht ▸ unaryTime_mem_boundaryTimes hq
  rw [hst] at hcentre
  have hs := (tendsto_windowCentre_sub_iff (fun m ↦ (u m).val.1) c σ ε ht₀ (fun m ↦ (hε m).ne')
    _).1 hcentre
  exact gaugeClauses_discBuilding_of_mem_side u hcomp0 hcomp1 hq hst hlink hvalid c σ ε hε hε0 hs

end Building

section Recorded

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {l₀ l₁ : O} {zc : D.Generators l₀ l₁} {d' : PolygonDomain 1}
  {w : FilledPolygon (D.expand 1 ![l₀, l₁] d') (L ∘ FloerGeometry.sideLabels ![l₀, l₁])
    (D.endPaths ![l₀, l₁] (unaryInputs D l₀ l₁ zc) zc)}
  {l : O} {δ : HolomorphicDisc I (L l) (J l)}
  {comp : Fin 2 → BuildingComponent D J} {parent : Fin 1 → Fin 2} {link : Fin 1 → BuildingLink}

/-- In the recorded case the disc lies on `l₀` if `t₀ = 0` and on `l₁` if `t₀ = 1`: validity of the
node forces it. -/
theorem unaryDiscBuilding_label
    (hcomp0 : comp 0 = .main 1 ![l₀, l₁] (unaryInputs D l₀ l₁ zc) zc d' w)
    (hcomp1 : comp 1 = .disc l δ) {s t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hlink : link 0 = .node (unaryFullStripChart d' (s, t₀) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J) :
    (t₀ = 0 → l = l₀) ∧ (t₀ = 1 → l = l₁) := by
  obtain ⟨h0, h1⟩ := sideLabels_of_valid hvalid hcomp0 hcomp1 ht₀ hlink
  exact ⟨fun h ↦ (h0 h).symm, fun h ↦ (h1 h).symm⟩

/-- **The recorded case.** Unary configurations of `D` on `(l₀, l₁)` from the chord `zc` to `zc`, a
two-component building with a unary main root of labels `(l₀, l₁)`, domain `d′` and both ends `zc`,
and a disc child at the boundary point of strip coordinate `(s, t₀)` (on the label `l₀` for `t₀ = 0`,
on `l₁` for `t₀ = 1`, `unaryDiscBuilding_label`): the gauge clauses hold. -/
theorem gaugeClauses_unaryDiscBuilding
    (u : ℕ → D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ zc) zc)
    (hcomp0 : comp 0 = .main 1 ![l₀, l₁] (unaryInputs D l₀ l₁ zc) zc d' w)
    (hcomp1 : comp 1 = .disc l δ) {s t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hlink : link 0 = .node (unaryFullStripChart d' (s, t₀) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (c σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    GaugeClauses D J ![l₀, l₁] (unaryInputs D l₀ l₁ zc) zc u ⟨⟨1, comp, parent, link⟩, hvalid⟩
      (discBuildingGauges u d' c σ t₀ ε) :=
  gaugeClauses_discBuilding u hcomp0 hcomp1 ht₀ hlink hvalid c σ ε hε hε0 hs

end Recorded

end JainFirst.Unconditional.DiscGaugeClauses
