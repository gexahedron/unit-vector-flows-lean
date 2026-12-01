module

public import JainFirst.Unconditional.Polygon.Caps.NeckConjugacy
public import JainFirst.Unconditional.Polygon.Caps.CapReflection
import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation

/-!
# The two literal caps are glued along necks (Seidel §11c, §11g)

The input cap `H` of an input end `i ≠ 0` (`inputCapW R γ i L δ`) and the output cap (`outputCapW R γ L δ`)
of an `AffineEndRadii` polygon satisfy the neck structure `CapNeck` on every window `[a, b]` with
`start < a`, `1 ≤ a`, `b ≤ L` (`L` the cap depth):

* `inputCapNeck`: jet map the identity (`inputCap_neck_jet`: equal raw jets and densities), cap boundary
  condition = polygon one in the source frame `C` (`inputCapPlanes_trace`);
* `outputCapNeck`: jet map the reflection `jetSign (a, b, c) = (a, -b, -c)` (`outputCap_neck_jet`), cap
  boundary condition from `outputCapPlanes_trace`;
* `capSymbol_jetSign`: `capSymbol J ∘ jetSign = -capSymbol J` (the sign `ε = -1` of the output cap).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Capping
  JainFirst.Unconditional.Polygon.Centre AffineEndRadiiCaps

/-- The cap symbol of a reflected jet is the negative cap symbol. -/
theorem capSymbol_jetSign {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)
    (j : V × V × V) : capSymbol J (jetSign j) = (-1 : ℝ) • capSymbol J j := by
  rw [capSymbol_apply, capSymbol_apply, jetSign_apply, map_neg, neg_one_smul, neg_add]

theorem jetSign_jetSign {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : V × V × V) :
    jetSign (jetSign j) = j := by
  simp [jetSign_apply]

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {R : AffineEndRadii d hn} {δ : ℝ}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {row : ℂ → (V × V × V) →L[ℝ] V}

/-- A boundary point of the surface whose inverse chart coordinate has positive depth is the end
chart image of a side point `(s, 0)` or `(s, 1)`. -/
theorem exists_side_point {i : Fin (n + 1)} (m : EndFrameModel K R δ F i row) {z : ℂ}
    (hzS : z ∈ d.surface) (hzB : z ∈ discBoundary)
    (hd : 0 < signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z)) :
    ∃ b' : Bool, R.chartCoordinate i z = ((R.chartCoordinate i z).1, if b' then 1 else 0) ∧
      ((R.chartCoordinate i z).1, if b' then (1 : ℝ) else 0) ∈ endHalfStrip (decide (i = 0)) ∧
      (PolygonData.endChart K i).toFun ((R.chartCoordinate i z).1, if b' then 1 else 0) = z := by
  set p := R.chartCoordinate i z with hpdef
  have hpS : p ∈ closedStrip := R.chartCoordinate_mem_closedStrip i hzS
  have hpz : R.strip i p = z := (R.chart_apply i hpS).symm.trans (R.chart_chartCoordinate i hzS)
  have ht : p.2 = 0 ∨ p.2 = 1 := by
    by_cases hi : i = 0
    · subst hi
      have hp0 : p.1 < 0 := by
        simp only [signedStripTailLength, decide_true, ↓reduceIte] at hd
        linarith
      exact strip_side_of_boundary_zero R hp0 hpS (hpz ▸ hzB)
    · have hp0 : 0 < p.1 := by
        simpa [signedStripTailLength, hi] using hd
      exact strip_side_of_boundary R hi hp0 hpS (hpz ▸ hzB)
  obtain ⟨b', hb'⟩ : ∃ b' : Bool, p = (p.1, if b' then 1 else 0) := by
    rcases ht with h0 | h1
    · exact ⟨false, by ext <;> simp [h0]⟩
    · exact ⟨true, by ext <;> simp [h1]⟩
  have hH : ((p.1, if b' then (1 : ℝ) else 0) : ℝ × ℝ) ∈ endHalfStrip (decide (i = 0)) := by
    rw [← hb']
    refine ⟨?_, hpS⟩
    by_cases hi : i = 0
    · simp only [signedStripTailLength, hi, decide_true, ↓reduceIte] at hd ⊢
      linarith
    · simp only [signedStripTailLength, hi, decide_false, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      linarith
  refine ⟨b', hb', hH, ?_⟩
  rw [m.end_eq hH, ← hb', R.chart_chartCoordinate i hzS]

/-- On a side point of the deep neck the polygon side index is the end model's side. -/
theorem side_eq_of_mem {i : Fin (n + 1)} (m : EndFrameModel K R δ F i row) {k : Fin (n + 1)}
    {z : ℂ} (hz : z ∈ d.side k) {b' : Bool} {s : ℝ}
    (hH : ((s, if b' then (1 : ℝ) else 0) : ℝ × ℝ) ∈ endHalfStrip (decide (i = 0)))
    (he : (PolygonData.endChart K i).toFun (s, if b' then 1 else 0) = z) : k = m.side b' := by
  have hz' : z ∈ d.side (m.side b') := he ▸ m.side_mem b' s hH
  by_contra h
  exact (Set.disjoint_left.mp (DiscBoundaryExpansion.originalSides_separated d h)) hz hz'

/-- **The input cap is glued to the input end `i ≠ 0` along every deep neck window.** -/
theorem inputCapNeck {i : Fin (n + 1)} (hi : i ≠ 0) (m : EndFrameModel K R δ F i row)
    (γ : CapPath m.c.form m.c.complexStructure m.c.lowerPlane m.c.upperPlane) {S : SobolevData}
    (hSeq : S = R.polygonSobolevData δ) {L a b : ℝ} (ha : m.start < a) (ha1 : 1 ≤ a)
    (hb : b ≤ L) :
    CapNeck m S (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L)
      (ContinuousLinearMap.id ℝ (V × V × V)) a b := by
  subst hSeq
  have hdep : ∀ q : ℝ × ℝ, signedStripTailLength (decide (i = 0)) q = q.1 := fun q ↦ by
    simp [signedStripTailLength, hi]
  have hneck : ∀ z ∈ capNeckRegion R i a b, ∀ ξ : ℂ → V,
      weightedJet (inputCapSobolevData R i L δ) (inputCapDomain d) ξ z =
          weightedJet (R.polygonSobolevData δ) d ξ z ∧
        (inputCapSobolevData R i L δ).density z = (R.polygonSobolevData δ).density z := by
    intro z hz ξ
    obtain ⟨-, hpI, -, hpz⟩ := capNeckRegion_spec R i (by linarith) hz
    have ht : (R.chartCoordinate i z).2 ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self (endInterior_subset_openStrip i hpI)
    have h1 : 1 ≤ (R.chartCoordinate i z).1 := by
      have := hz.2.1
      rw [hdep] at this
      linarith
    have h2 : (R.chartCoordinate i z).1 ≤ L := by
      have := hz.2.2
      rw [hdep] at this
      linarith
    have := inputCap_neck_jet R hi (L := L) (δ := δ) h1 h2 ht ξ
    rwa [hpz] at this
  refine ⟨ha, fun z hz ↦ ?_, fun z hz ξ ↦ (hneck z hz ξ).1, fun z hz ↦ (hneck z hz fun _ ↦ 0).2,
    fun k z hz hza hzb ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [inputCapDomain, mem_capDomain_surface]
    exact ⟨hz.1, fun h ↦ hz.2 ⟨0, h.symm⟩⟩
  · have hzS : z ∈ d.surface := side_subset_surface' d k hz
    have hpos : 0 < signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) := by linarith
    obtain ⟨b', hb', hH, he⟩ := exists_side_point m hzS (side_subset_discBoundary d k hz) hpos
    have hk := side_eq_of_mem m hz hH he
    subst hk
    rw [hdep] at hza hzb
    obtain ⟨hside, htr⟩ := inputCapPlanes_trace R m hi γ (L := L) (s := (R.chartCoordinate i z).1)
      (by linarith) (by linarith) b'
    rw [he] at hside htr
    refine ⟨hside, fun v ↦ ?_⟩
    rw [hb']
    exact htr v

/-- **The output cap is glued to the output end along every deep neck window** (jet reflection). -/
theorem outputCapNeck (m : EndFrameModel K R δ F 0 row)
    (γ : CapPath m.c.form m.c.complexStructure m.c.upperPlane m.c.lowerPlane) {S : SobolevData}
    (hSeq : S = R.polygonSobolevData δ) {L a b : ℝ} (ha : m.start < a) (ha1 : 1 ≤ a)
    (hb : b ≤ L) :
    CapNeck m S (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L)
      (jetSign : (V × V × V) →L[ℝ] (V × V × V)) a b := by
  subst hSeq
  have hdep : ∀ q : ℝ × ℝ, signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q = -q.1 :=
    fun q ↦ by simp [signedStripTailLength]
  have hneck : ∀ z ∈ capNeckRegion R 0 a b, ∀ ξ : ℂ → V,
      weightedJet (outputCapSobolevData R L δ) (outputCapDomain d hn) ξ z =
          jetSign (weightedJet (R.polygonSobolevData δ) d ξ z) ∧
        (outputCapSobolevData R L δ).density z = (R.polygonSobolevData δ).density z := by
    intro z hz ξ
    obtain ⟨-, hpI, -, hpz⟩ := capNeckRegion_spec R 0 (by linarith) hz
    have ht : (R.chartCoordinate 0 z).2 ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hpI)
    have h1 : 1 ≤ -(R.chartCoordinate 0 z).1 := by
      have := hz.2.1
      rw [hdep] at this
      linarith
    have h2 : -(R.chartCoordinate 0 z).1 ≤ L := by
      have := hz.2.2
      rw [hdep] at this
      linarith
    have := outputCap_neck_jet R (hn := hn) (L := L) (δ := δ) h1 h2 ht ξ
    rw [hpz] at this
    exact ⟨this.1.trans (jetSign_apply _).symm, this.2⟩
  refine ⟨ha, fun z hz ↦ ?_, fun z hz ξ ↦ (hneck z hz ξ).1, fun z hz ↦ (hneck z hz fun _ ↦ 0).2,
    fun k z hz hza hzb ↦ ?_, jetSign_jetSign, fun _ ↦ rfl⟩
  · rw [outputCapDomain, mem_capDomain_surface]
    exact ⟨hz.1, fun h ↦ hz.2 ⟨_, h.symm⟩⟩
  · have hzS : z ∈ d.surface := side_subset_surface' d k hz
    have hpos : 0 < signedStripTailLength (decide ((0 : Fin (n + 1)) = 0))
        (R.chartCoordinate 0 z) := by linarith
    obtain ⟨b', hb', hH, he⟩ := exists_side_point m hzS (side_subset_discBoundary d k hz) hpos
    have hk := side_eq_of_mem m hz hH he
    subst hk
    rw [hdep] at hza hzb
    obtain ⟨hside, htr⟩ := outputCapPlanes_trace R m γ (L := L) (s := (R.chartCoordinate 0 z).1)
      (by linarith) (by linarith) b'
    rw [he] at hside htr
    refine ⟨hside, fun v ↦ ?_⟩
    rw [hb']
    exact htr v

end JainFirst.Unconditional.Polygon.Caps
