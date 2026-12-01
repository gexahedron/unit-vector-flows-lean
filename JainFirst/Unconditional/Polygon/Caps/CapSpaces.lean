module

public import JainFirst.Unconditional.Polygon.Caps.SelectedCaps
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.NativeInterface.V2.HarmonicPolygonSobolev

/-!
# Cylindrical weighted Sobolev spaces on the caps (Seidel (8.15)–(8.16) on `H`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8h–i, (8.15)–(8.16): the `W^{1,p}` and
`L^p` spaces of a surface with strip-like ends use cylindrical metrics on the ends and the weight
`e^{δ |s|}`; here they are built on the one-ended caps `H` of §11g / (11.39), at exponent `4`, with the
cap Sobolev data and the Lagrangian cap boundary conditions:

* `inputCapW R γ i L δ = PolygonW1p (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L) 4`
  and `inputCapY R i L δ = PolygonLp (inputCapSobolevData R i L δ) 4`; `outputCapW`, `outputCapY` likewise.
  They are complete (closed spans in `Lp`).
* At the selected centre: `selectedInputCapW M γ i L`, `selectedOutputCapW M γ L` (and targets) on the
  harmonic radii `Rh` at the selected weight `δ⋆ = selectedWeight G φ`.
* `inputCapSpace_data`, `outputCapSpace_data`: validity of the norm data, cylindrical normalization on
  the cap end, and, on the neck `1 ≤ |s| ≤ L` of the capped polygon end, agreement of the raw weighted
  jets of every field with the polygon ones (equal for input caps; for the output cap up to the jet
  reflection `(a, b, c) ↦ (a, -b, -c)`), together with equality of the densities and of the two
  surfaces near the neck (`surface_eventuallyEq_closedDisc`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Near a point of the closed disc which is not a puncture, a punctured surface is the closed disc. -/
theorem surface_eventuallyEq_closedDisc {m : ℕ} (e : PolygonDomain m) {z : ℂ}
    (hz : z ∉ range e.puncture) : e.surface =ᶠ[𝓝 z] closedDisc := by
  have hT : IsClosed (range e.puncture) := (finite_range e.puncture).isClosed
  filter_upwards [hT.isOpen_compl.mem_nhds hz] with w hw
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hw⟩⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

/-- **The weighted `W^{1,4}` space of the input cap of end `i`.** -/
abbrev inputCapW (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L δ : ℝ) :=
  PolygonW1p (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L) 4

/-- **The weighted `L^4` target of the input cap of end `i`.** -/
abbrev inputCapY (i : Fin (n + 1)) (L δ : ℝ) := PolygonLp (V := V) (inputCapSobolevData R i L δ) 4

/-- **The weighted `W^{1,4}` space of the output cap.** -/
abbrev outputCapW (γ : CapPath Ω J Λs Λe) (L δ : ℝ) :=
  PolygonW1p (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L) 4

/-- **The weighted `L^4` target of the output cap.** -/
abbrev outputCapY (L δ : ℝ) := PolygonLp (V := V) (outputCapSobolevData R L δ) 4

theorem inputCapW_completeSpace [CompleteSpace V] (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1))
    (L δ : ℝ) : CompleteSpace (inputCapW R γ i L δ) := inferInstance

theorem outputCapW_completeSpace [CompleteSpace V] (γ : CapPath Ω J Λs Λe) (L δ : ℝ) :
    CompleteSpace (outputCapW R γ L δ) := inferInstance

/-- On the input neck the two surfaces coincide near the point. -/
theorem inputNeck_surfaces {i : Fin (n + 1)} (hi : i ≠ 0) {p : ℝ × ℝ} (hp0 : 0 ≤ p.1)
    (ht : p.2 ∈ Icc (0 : ℝ) 1) :
    R.strip i p ∈ d.surface ∧ R.strip i p ∈ (inputCapDomain d).surface ∧
      (inputCapDomain d).surface =ᶠ[𝓝 (R.strip i p)] d.surface := by
  have hpE : p ∈ endHalfStrip (decide (i = 0)) := by
    simp only [hi, decide_false]
    exact ⟨by simpa using hp0, ht⟩
  have hz : R.strip i p = (R.chart i).toFun p := (R.chart_apply i ht).symm
  have hzS : R.strip i p ∈ d.surface := hz ▸ (R.chart i).mapsTo_surface hpE
  have hzC : R.strip i p ∈ (inputCapDomain d).surface := by
    rw [inputCapDomain, mem_capDomain_surface]
    exact ⟨hzS.1, fun h ↦ hzS.2 ⟨0, h.symm⟩⟩
  exact ⟨hzS, hzC, (surface_eventuallyEq_closedDisc _ hzC.2).trans
    (surface_eventuallyEq_closedDisc _ hzS.2).symm⟩

/-- **Neck agreement of the input cap norm with the polygon norm**: on the neck `1 ≤ s ≤ L` of the
input end `i ≠ 0`, the raw weighted jets of every field and the densities coincide. -/
theorem inputCap_neck_jet {i : Fin (n + 1)} (hi : i ≠ 0) {L δ : ℝ} {p : ℝ × ℝ} (hp1 : 1 ≤ p.1)
    (hpL : p.1 ≤ L) (ht : p.2 ∈ Icc (0 : ℝ) 1) (ξ : ℂ → V) :
    weightedJet (inputCapSobolevData R i L δ) (inputCapDomain d) ξ (R.strip i p) =
        weightedJet (R.polygonSobolevData δ) d ξ (R.strip i p) ∧
      (inputCapSobolevData R i L δ).density (R.strip i p) =
        (R.polygonSobolevData δ).density (R.strip i p) := by
  obtain ⟨h1, h2, h3, h4⟩ := inputCapSobolevData_eq_polygon R i hi (δ := δ) hp1 hpL ht
  obtain ⟨-, -, hS⟩ := inputNeck_surfaces R hi (by linarith) ht
  refine ⟨?_, h3⟩
  simp only [weightedJet, h1, h2, h4, fderivWithin_congr_set hS]

/-- On the output neck the two surfaces coincide near the point. -/
theorem outputNeck_surfaces {q : ℝ × ℝ} (hq0 : q.1 ≤ 0) (ht : q.2 ∈ Icc (0 : ℝ) 1) :
    R.strip 0 q ∈ d.surface ∧ R.strip 0 q ∈ (outputCapDomain d hn).surface ∧
      (outputCapDomain d hn).surface =ᶠ[𝓝 (R.strip 0 q)] d.surface := by
  have hqE : q ∈ endHalfStrip (decide ((0 : Fin (n + 1)) = 0)) := by
    rw [decide_eq_true rfl]
    exact ⟨by simpa using hq0, ht⟩
  have hz : R.strip 0 q = (R.chart 0).toFun q := (R.chart_apply 0 ht).symm
  have hzS : R.strip 0 q ∈ d.surface := hz ▸ (R.chart 0).mapsTo_surface hqE
  have hzC : R.strip 0 q ∈ (outputCapDomain d hn).surface := by
    rw [outputCapDomain, mem_capDomain_surface]
    exact ⟨hzS.1, fun h ↦ hzS.2 ⟨_, h.symm⟩⟩
  exact ⟨hzS, hzC, (surface_eventuallyEq_closedDisc _ hzC.2).trans
    (surface_eventuallyEq_closedDisc _ hzS.2).symm⟩

/-- **Neck agreement of the output cap norm with the polygon norm, up to the jet reflection**: on the
output neck `1 ≤ -s ≤ L` the raw weighted cap jet of every field is `(a, -b, -c)` for the polygon jet
`(a, b, c)`, and the densities coincide. -/
theorem outputCap_neck_jet {L δ : ℝ} {q : ℝ × ℝ} (hq1 : 1 ≤ -q.1) (hqL : -q.1 ≤ L)
    (ht : q.2 ∈ Icc (0 : ℝ) 1) (ξ : ℂ → V) :
    let w := weightedJet (R.polygonSobolevData δ) d ξ (R.strip 0 q)
    weightedJet (outputCapSobolevData R L δ) (outputCapDomain d hn) ξ (R.strip 0 q) =
        (w.1, -w.2.1, -w.2.2) ∧
      (outputCapSobolevData R L δ).density (R.strip 0 q) =
        (R.polygonSobolevData δ).density (R.strip 0 q) := by
  intro w
  obtain ⟨h1, h2, h3, h4⟩ := outputCapSobolevData_eq_polygon_reflect R (δ := δ) hq1 hqL ht
  obtain ⟨-, -, hS⟩ := outputNeck_surfaces R (by linarith) ht
  refine ⟨?_, h3⟩
  simp only [w, weightedJet, h1, h2, h4, fderivWithin_congr_set hS, map_neg, Prod.smul_mk, smul_neg]

/-- **The input cap space data** (Seidel (8.15)–(8.16) on `H`): valid norm data on the cap surface,
cylindrical normalization on the cap end, and neck agreement with the polygon norm. -/
theorem inputCapSpace_data {i : Fin (n + 1)} (hi : i ≠ 0) {L : ℝ} (hL : 0 ≤ L) (δ : ℝ) :
    (inputCapSobolevData R i L δ).Valid (inputCapDomain d) ∧
      (∀ p ∈ interior (endHalfStrip true),
        let e := (inputCapEnd R i).toFun
        (inputCapSobolevData R i L δ).first (e p) = fderiv ℝ e p (1, 0) ∧
          (inputCapSobolevData R i L δ).second (e p) = fderiv ℝ e p (0, 1) ∧
          (inputCapSobolevData R i L δ).density (e p) *
              ENNReal.ofReal (‖fderiv ℝ e p (1, 0)‖ ^ 2) = 1 ∧
          (inputCapSobolevData R i L δ).weight (e p) = Real.exp (δ * |p.1|)) ∧
      ∀ p : ℝ × ℝ, 1 ≤ p.1 → p.1 ≤ L → p.2 ∈ Icc (0 : ℝ) 1 → ∀ ξ : ℂ → V,
        weightedJet (inputCapSobolevData R i L δ) (inputCapDomain d) ξ (R.strip i p) =
            weightedJet (R.polygonSobolevData δ) d ξ (R.strip i p) ∧
          (inputCapSobolevData R i L δ).density (R.strip i p) =
            (R.polygonSobolevData δ).density (R.strip i p) :=
  ⟨inputCapSobolevData_valid R i hL δ, fun _ hp ↦ inputCapSobolevData_cylindrical R i hL δ hp,
    fun _ hp1 hpL ht ξ ↦ inputCap_neck_jet R hi hp1 hpL ht ξ⟩

/-- **The output cap space data**: valid norm data, cylindrical normalization on the output cap end,
and neck agreement with the polygon norm up to the jet reflection. -/
theorem outputCapSpace_data {L : ℝ} (hL : 0 ≤ L) (δ : ℝ) :
    (outputCapSobolevData R L δ).Valid (outputCapDomain d hn) ∧
      (∀ p ∈ interior (endHalfStrip true),
        let e := (outputCapEnd R).toFun
        (outputCapSobolevData R L δ).first (e p) = fderiv ℝ e p (1, 0) ∧
          (outputCapSobolevData R L δ).second (e p) = fderiv ℝ e p (0, 1) ∧
          (outputCapSobolevData R L δ).density (e p) *
              ENNReal.ofReal (‖fderiv ℝ e p (1, 0)‖ ^ 2) = 1 ∧
          (outputCapSobolevData R L δ).weight (e p) = Real.exp (δ * |p.1|)) ∧
      ∀ q : ℝ × ℝ, 1 ≤ -q.1 → -q.1 ≤ L → q.2 ∈ Icc (0 : ℝ) 1 → ∀ ξ : ℂ → V,
        let w := weightedJet (R.polygonSobolevData δ) d ξ (R.strip 0 q)
        weightedJet (outputCapSobolevData R L δ) (outputCapDomain d hn) ξ (R.strip 0 q) =
            (w.1, -w.2.1, -w.2.2) ∧
          (outputCapSobolevData R L δ).density (R.strip 0 q) =
            (R.polygonSobolevData δ).density (R.strip 0 q) :=
  ⟨outputCapSobolevData_valid R hL δ, fun _ hp ↦ outputCapSobolevData_cylindrical R hL δ hp,
    fun _ hq1 hqL ht ξ ↦ outputCap_neck_jet R hq1 hqL ht ξ⟩

section Core

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {δ : ℝ} {F : Fin (n + 1) → ℂ → Submodule ℝ V}

theorem isCompact_strip_image (i : Fin (n + 1)) (a b : ℝ) :
    IsCompact (R.strip i '' (Icc a b ×ˢ Icc (0 : ℝ) 1)) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun _p hp ↦
    (R.strip_contDiffAt i hp.2).continuousAt.continuousWithinAt

omit [FiniteDimensional ℝ V] in
theorem tsupport_transport_subset (C : ℂ → V →L[ℝ] V) (ξ : ℂ → V) :
    tsupport (fun z ↦ C z (ξ z)) ⊆ tsupport ξ :=
  closure_mono fun z hz ↦ fun h0 ↦ hz (by simp only [h0, map_zero])

/-- A point of the closed strip with `s > 0` whose chart image is on the circle is on a side. -/
theorem strip_side_of_boundary {i : Fin (n + 1)} (hi : i ≠ 0) {p : ℝ × ℝ} (hp0 : 0 < p.1)
    (ht : p.2 ∈ Icc (0 : ℝ) 1) (hb : R.strip i p ∈ discBoundary) : p.2 = 0 ∨ p.2 = 1 := by
  by_contra h
  have h0 : p.2 ≠ 0 := fun e ↦ h (Or.inl e)
  have h1' : p.2 ≠ 1 := fun e ↦ h (Or.inr e)
  have hint : p ∈ interior (endHalfStrip (decide (i = 0))) := by
    simp only [hi, decide_false]
    rw [mem_interior_endHalfStrip_iff]
    exact ⟨by simpa using hp0, lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1'⟩
  have ho := (R.chart i).mapsTo_interior p hint
  rw [R.chart_apply i ht] at ho
  have h1 : ‖R.strip i p‖ < 1 := by simpa using ho
  have h2 : ‖R.strip i p‖ = 1 := by simpa using hb
  linarith

theorem strip_side_of_boundary_zero {p : ℝ × ℝ} (hp0 : p.1 < 0) (ht : p.2 ∈ Icc (0 : ℝ) 1)
    (hb : R.strip 0 p ∈ discBoundary) : p.2 = 0 ∨ p.2 = 1 := by
  by_contra h
  have h0 : p.2 ≠ 0 := fun e ↦ h (Or.inl e)
  have h1' : p.2 ≠ 1 := fun e ↦ h (Or.inr e)
  have hint : p ∈ interior (endHalfStrip (decide ((0 : Fin (n + 1)) = 0))) := by
    rw [decide_eq_true rfl, mem_interior_endHalfStrip_iff]
    exact ⟨by simpa using hp0, lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1'⟩
  have ho := (R.chart 0).mapsTo_interior p hint
  rw [R.chart_apply 0 ht] at ho
  have h1 : ‖R.strip 0 p‖ < 1 := by simpa using ho
  have h2 : ‖R.strip 0 p‖ = 1 := by simpa using hb
  linarith

/-- **Smooth-core compatibility of the input cap** (transport of polygon fields on the neck): a smooth
polygon field supported in the deep neck `start < a ≤ s ≤ b ≤ L` of the input end `i ≠ 0` and
satisfying the polygon boundary condition, read in the source frame `C` of the end model
(`η z = C (Γ z) (ξ z)`, `Γ` the inverse chart), is a smooth compactly supported field on the input cap
satisfying the cap boundary condition: a generating field of the cap core `polygonCore`. -/
theorem inputCap_coreField {i : Fin (n + 1)} {row : ℂ → (V × V × V) →L[ℝ] V}
    (m : EndFrameModel K R δ F i row) (hi : i ≠ 0)
    (γ : CapPath m.c.form m.c.complexStructure m.c.lowerPlane m.c.upperPlane) {L a b : ℝ}
    (ha : m.start < a) (hbL : b ≤ L) {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hsupp : tsupport ξ ⊆ R.strip i '' (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hbc : ∀ k z, z ∈ d.side k → ξ z ∈ F k z) :
    ContDiffOn ℝ ∞ (fun z ↦ m.C (R.chartCoordinate i z) (ξ z)) (inputCapDomain d).surface ∧
      (∃ C : Set ℂ, IsCompact C ∧ C ⊆ (inputCapDomain d).surface ∧
        tsupport (fun z ↦ m.C (R.chartCoordinate i z) (ξ z)) ⊆ C) ∧
      ∀ k z, z ∈ (inputCapDomain d).side k →
        m.C (R.chartCoordinate i z) (ξ z) ∈ inputCapPlanes R γ i L k z := by
  have ha0 : 0 < a := lt_of_le_of_lt m.start_nonneg ha
  have hN : ∀ z ∈ R.strip i '' (Icc a b ×ˢ Icc (0 : ℝ) 1), ∃ p : ℝ × ℝ, a ≤ p.1 ∧ p.1 ≤ b ∧
      p.2 ∈ Icc (0 : ℝ) 1 ∧ R.strip i p = z := by
    rintro z ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨p, h1, h2, h3, rfl⟩
  refine ⟨fun z hz ↦ ?_, ⟨_, isCompact_strip_image R i a b, ?_,
    (tsupport_transport_subset _ ξ).trans hsupp⟩, fun k z hz ↦ ?_⟩
  · by_cases hzt : z ∈ tsupport ξ
    · obtain ⟨p, hpa, hpb, ht, rfl⟩ := hN _ (hsupp hzt)
      obtain ⟨hzS, -, hS⟩ := inputNeck_surfaces R hi (by linarith) ht
      rw [contDiffWithinAt_congr_set hS]
      have hΓp : R.chartCoordinate i (R.strip i p) = p := by
        rw [← R.chart_apply i ht, R.chartCoordinate_chart i ht]
      have hΓ := (R.chartCoordinate_contDiffAt i hzS).contDiffWithinAt (s := d.surface)
      have hpDeep : p ∈ endDeep (decide (i = 0)) m.start := by
        refine ⟨?_, ht⟩
        simp only [mem_ofPred_eq, signedStripTailLength, hi, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        linarith
      have hC : ContDiffWithinAt ℝ ∞ m.C (endDeep (decide (i = 0)) m.start)
          (R.chartCoordinate i (R.strip i p)) := by
        rw [hΓp]
        exact m.C_smooth p hpDeep
      have hpre : R.chartCoordinate i ⁻¹' endDeep (decide (i = 0)) m.start ∈
          𝓝[d.surface] (R.strip i p) := by
        have hcont := (R.chartCoordinate_contDiffAt i hzS).continuousAt
        have hopen : {q : ℝ × ℝ | m.start < q.1} ∈ 𝓝 (R.chartCoordinate i (R.strip i p)) := by
          rw [hΓp]
          exact (isOpen_lt continuous_const continuous_fst).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcont.preimage_mem_nhds hopen)]
          with w hw hw'
        refine ⟨?_, R.chartCoordinate_mem_closedStrip i hw⟩
        simpa [signedStripTailLength, hi] using hw'
      exact (hC.comp_of_preimage_mem_nhdsWithin _ hΓ hpre).clm_apply (hξ _ hzS)
    · have hev : (fun w ↦ m.C (R.chartCoordinate i w) (ξ w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hzt] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, map_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro z hz
    obtain ⟨p, hpa, -, ht, rfl⟩ := hN z hz
    exact (inputNeck_surfaces R hi (by linarith) ht).2.1
  · have hk : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk
    by_cases hzt : z ∈ tsupport ξ
    · obtain ⟨p, hpa, hpb, ht, rfl⟩ := hN _ (hsupp hzt)
      have hbd : R.strip i p ∈ discBoundary := by
        have h : R.strip i p ∈ ⋃ j, (inputCapDomain d).side j := mem_iUnion.2 ⟨0, hz⟩
        rw [DiscBoundaryExpansion.originalSides_partition] at h
        exact h.2
      obtain ⟨b', hb'⟩ : ∃ b' : Bool, p = (p.1, if b' then 1 else 0) := by
        rcases strip_side_of_boundary R hi (by linarith) ht hbd with h0 | h1
        · exact ⟨false, by ext <;> simp [h0]⟩
        · exact ⟨true, by ext <;> simp [h1]⟩
      have hΓp : R.chartCoordinate i (R.strip i p) = p := by
        rw [← R.chart_apply i ht, R.chartCoordinate_chart i ht]
      have hq : ((p.1, if b' then 1 else 0) : ℝ × ℝ) ∈ endHalfStrip (decide (i = 0)) := by
        rw [← hb']
        simp only [hi, decide_false]
        exact ⟨by simpa using (show (0 : ℝ) ≤ p.1 by linarith), ht⟩
      have he : (PolygonData.endChart K i).toFun p = R.strip i p := by
        rw [hb', m.end_eq hq, R.chart_apply i hq.2]
      obtain ⟨-, htr⟩ := inputCapPlanes_trace R m hi γ (L := L) (s := p.1)
        (by linarith) (by linarith) b'
      rw [← hb', he] at htr
      rw [hΓp]
      have hside := m.side_mem b' p.1 hq
      rw [← hb', he] at hside
      exact (htr (ξ (R.strip i p))).1 (hbc _ _ hside)
    · rw [image_eq_zero_of_notMem_tsupport hzt, map_zero]
      exact Submodule.zero_mem _

/-- **Smooth-core compatibility of the output cap**: the analogue of `inputCap_coreField` on the deep
output neck `start < a ≤ -s ≤ b ≤ L`, with the reversed cap boundary condition. -/
theorem outputCap_coreField {row : ℂ → (V × V × V) →L[ℝ] V}
    (m : EndFrameModel K R δ F 0 row)
    (γ : CapPath m.c.form m.c.complexStructure m.c.upperPlane m.c.lowerPlane) {L a b : ℝ}
    (ha : m.start < a) (hbL : b ≤ L) {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hsupp : tsupport ξ ⊆ R.strip 0 '' (Icc (-b) (-a) ×ˢ Icc (0 : ℝ) 1))
    (hbc : ∀ k z, z ∈ d.side k → ξ z ∈ F k z) :
    ContDiffOn ℝ ∞ (fun z ↦ m.C (R.chartCoordinate 0 z) (ξ z)) (outputCapDomain d hn).surface ∧
      (∃ C : Set ℂ, IsCompact C ∧ C ⊆ (outputCapDomain d hn).surface ∧
        tsupport (fun z ↦ m.C (R.chartCoordinate 0 z) (ξ z)) ⊆ C) ∧
      ∀ k z, z ∈ (outputCapDomain d hn).side k →
        m.C (R.chartCoordinate 0 z) (ξ z) ∈ outputCapPlanes R γ L k z := by
  have ha0 : 0 < a := lt_of_le_of_lt m.start_nonneg ha
  have hN : ∀ z ∈ R.strip 0 '' (Icc (-b) (-a) ×ˢ Icc (0 : ℝ) 1), ∃ q : ℝ × ℝ, -b ≤ q.1 ∧
      q.1 ≤ -a ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ R.strip 0 q = z := by
    rintro z ⟨q, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨q, h1, h2, h3, rfl⟩
  refine ⟨fun z hz ↦ ?_, ⟨_, isCompact_strip_image R 0 (-b) (-a), ?_,
    (tsupport_transport_subset _ ξ).trans hsupp⟩, fun k z hz ↦ ?_⟩
  · by_cases hzt : z ∈ tsupport ξ
    · obtain ⟨q, hqb, hqa, ht, rfl⟩ := hN _ (hsupp hzt)
      obtain ⟨hzS, -, hS⟩ := outputNeck_surfaces R (by linarith) ht
      rw [contDiffWithinAt_congr_set hS]
      have hΓq : R.chartCoordinate 0 (R.strip 0 q) = q := by
        rw [← R.chart_apply 0 ht, R.chartCoordinate_chart 0 ht]
      have hΓ := (R.chartCoordinate_contDiffAt 0 hzS).contDiffWithinAt (s := d.surface)
      have hqDeep : q ∈ endDeep (decide ((0 : Fin (n + 1)) = 0)) m.start := by
        refine ⟨?_, ht⟩
        simp only [mem_ofPred_eq, signedStripTailLength, decide_true, ↓reduceIte]
        linarith
      have hC : ContDiffWithinAt ℝ ∞ m.C (endDeep (decide ((0 : Fin (n + 1)) = 0)) m.start)
          (R.chartCoordinate 0 (R.strip 0 q)) := by
        rw [hΓq]
        exact m.C_smooth q hqDeep
      have hpre : R.chartCoordinate 0 ⁻¹' endDeep (decide ((0 : Fin (n + 1)) = 0)) m.start ∈
          𝓝[d.surface] (R.strip 0 q) := by
        have hcont := (R.chartCoordinate_contDiffAt 0 hzS).continuousAt
        have hopen : {p : ℝ × ℝ | m.start < -p.1} ∈ 𝓝 (R.chartCoordinate 0 (R.strip 0 q)) := by
          rw [hΓq]
          exact (isOpen_lt continuous_const continuous_fst.neg).mem_nhds
            (show m.start < -q.1 by linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcont.preimage_mem_nhds hopen)]
          with w hw hw'
        refine ⟨?_, R.chartCoordinate_mem_closedStrip 0 hw⟩
        simpa [signedStripTailLength] using hw'
      exact (hC.comp_of_preimage_mem_nhdsWithin _ hΓ hpre).clm_apply (hξ _ hzS)
    · have hev : (fun w ↦ m.C (R.chartCoordinate 0 w) (ξ w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hzt] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, map_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro z hz
    obtain ⟨q, -, hqa, ht, rfl⟩ := hN z hz
    exact (outputNeck_surfaces R (by linarith) ht).2.1
  · have hk : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk
    by_cases hzt : z ∈ tsupport ξ
    · obtain ⟨q, hqb, hqa, ht, rfl⟩ := hN _ (hsupp hzt)
      have hbd : R.strip 0 q ∈ discBoundary := by
        have h : R.strip 0 q ∈ ⋃ j, (outputCapDomain d hn).side j := mem_iUnion.2 ⟨0, hz⟩
        rw [DiscBoundaryExpansion.originalSides_partition] at h
        exact h.2
      obtain ⟨b', hb'⟩ : ∃ b' : Bool, q = (q.1, if b' then 1 else 0) := by
        rcases strip_side_of_boundary_zero R (by linarith) ht hbd with h0 | h1
        · exact ⟨false, by ext <;> simp [h0]⟩
        · exact ⟨true, by ext <;> simp [h1]⟩
      have hΓq : R.chartCoordinate 0 (R.strip 0 q) = q := by
        rw [← R.chart_apply 0 ht, R.chartCoordinate_chart 0 ht]
      have hq : ((q.1, if b' then 1 else 0) : ℝ × ℝ) ∈ endHalfStrip (decide ((0 : Fin (n + 1)) = 0)) := by
        rw [← hb', decide_eq_true rfl]
        exact ⟨by simp only [↓reduceIte]; linarith, ht⟩
      have he : (PolygonData.endChart K 0).toFun q = R.strip 0 q := by
        rw [hb', m.end_eq hq, R.chart_apply 0 hq.2]
      obtain ⟨-, htr⟩ := outputCapPlanes_trace R m γ (L := L) (s := q.1)
        (by linarith) (by linarith) b'
      rw [← hb', he] at htr
      rw [hΓq]
      have hside := m.side_mem b' q.1 hq
      rw [← hb', he] at hside
      exact (htr (ξ (R.strip 0 q))).1 (hbc _ _ hside)
    · rw [image_eq_zero_of_notMem_tsupport hzt, map_zero]
      exact Submodule.zero_mem _

end Core

section Selected

open JainFirst.Floer.V4 JainFirst.Unconditional.Polygon.Chart

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {m : ℕ} {hm : 2 ≤ m} {X : Fin (m + 1) → Label} {d₀ : NormalizedDomain m}
  {x : ∀ i : Fin m, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last m))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData m X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "labels" => FloerGeometry.sideLabels X
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hm (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) m X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hm

/-- **The cap space of the input end `i` at the selected centre**: `W^{1,4}` at the selected weight
`δ⋆` on the selected radii, with the cap boundary condition of a cap path of the selected end model. -/
abbrev selectedInputCapW (M : SelectedLocalModel G φ a hm X d₀ x z u) (i : Fin (m + 1)) (L : ℝ)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane) :=
  inputCapW (Rh) γ i L (δ⋆)

/-- The `L^4` target of the selected input cap. -/
abbrev selectedInputCapY (_M : SelectedLocalModel G φ a hm X d₀ x z u) (i : Fin (m + 1)) (L : ℝ) :=
  inputCapY (V := Fibre) (Rh) i L (δ⋆)

/-- **The cap space of the output end at the selected centre** (reversed cap path). -/
abbrev selectedOutputCapW (M : SelectedLocalModel G φ a hm X d₀ x z u) (L : ℝ)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane) :=
  outputCapW (Rh) γ L (δ⋆)

/-- The `L^4` target of the selected output cap. -/
abbrev selectedOutputCapY (_M : SelectedLocalModel G φ a hm X d₀ x z u) (L : ℝ) :=
  outputCapY (V := Fibre) (Rh) L (δ⋆)

theorem harmonicPolygonSobolevData_eq (d : Domain m) (hm : 2 ≤ m) (δ : ℝ) :
    harmonicPolygonSobolevData d hm δ = (harmonicAffineEndRadii d hm).polygonSobolevData δ := by
  unfold harmonicPolygonSobolevData
  rfl

/-- **Neck agreement with the literal polygon norm `Sₕ`** for the selected input caps. -/
theorem selectedInputCap_neck_jet (_M : SelectedLocalModel G φ a hm X d₀ x z u) {i : Fin (m + 1)}
    (hi : i ≠ 0) {L : ℝ} {p : ℝ × ℝ} (hp1 : 1 ≤ p.1) (hpL : p.1 ≤ L) (ht : p.2 ∈ Icc (0 : ℝ) 1)
    (ξ : ℂ → Fibre) :
    weightedJet (inputCapSobolevData (Rh) i L (δ⋆)) (inputCapDomain d₀.val) ξ ((Rh).strip i p) =
        weightedJet (Sₕ) d₀.val ξ ((Rh).strip i p) ∧
      (inputCapSobolevData (Rh) i L (δ⋆)).density ((Rh).strip i p) =
        (Sₕ).density ((Rh).strip i p) := by
  rw [harmonicPolygonSobolevData_eq]
  exact inputCap_neck_jet (Rh) hi hp1 hpL ht ξ

/-- **Neck agreement with the literal polygon norm `Sₕ`** for the selected output cap (jet
reflection). -/
theorem selectedOutputCap_neck_jet (_M : SelectedLocalModel G φ a hm X d₀ x z u) {L : ℝ}
    {q : ℝ × ℝ} (hq1 : 1 ≤ -q.1) (hqL : -q.1 ≤ L) (ht : q.2 ∈ Icc (0 : ℝ) 1) (ξ : ℂ → Fibre) :
    let w := weightedJet (Sₕ) d₀.val ξ ((Rh).strip 0 q)
    weightedJet (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hm)) ξ ((Rh).strip 0 q) =
        (w.1, -w.2.1, -w.2.2) ∧
      (outputCapSobolevData (Rh) L (δ⋆)).density ((Rh).strip 0 q) =
        (Sₕ).density ((Rh).strip 0 q) := by
  rw [harmonicPolygonSobolevData_eq]
  exact outputCap_neck_jet (Rh) hq1 hqL ht ξ

/-- **Smooth-core compatibility for the selected input caps**: polygon fields of the literal centre
space (boundary planes `planes M.A`) supported in the deep neck, read in the selected end frame, are
generating fields of the selected input cap core. -/
theorem selectedInputCap_coreField (M : SelectedLocalModel G φ a hm X d₀ x z u) {i : Fin (m + 1)}
    (hi : i ≠ 0)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane)
    {L a' b : ℝ} (ha : (selectedEndModel M i).start < a') (hbL : b ≤ L) {ξ : ℂ → Fibre}
    (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface)
    (hsupp : tsupport ξ ⊆ (Rh).strip i '' (Icc a' b ×ˢ Icc (0 : ℝ) 1))
    (hbc : ∀ k w, w ∈ d₀.val.side k →
      ξ w ∈ GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide k w) :
    ContDiffOn ℝ ∞ (fun w ↦ (selectedEndModel M i).C ((Rh).chartCoordinate i w) (ξ w))
        (inputCapDomain d₀.val).surface ∧
      (∃ C : Set ℂ, IsCompact C ∧ C ⊆ (inputCapDomain d₀.val).surface ∧
        tsupport (fun w ↦ (selectedEndModel M i).C ((Rh).chartCoordinate i w) (ξ w)) ⊆ C) ∧
      ∀ k w, w ∈ (inputCapDomain d₀.val).side k →
        (selectedEndModel M i).C ((Rh).chartCoordinate i w) (ξ w) ∈ inputCapPlanes (Rh) γ i L k w :=
  inputCap_coreField (Rh) (selectedEndModel M i) hi γ ha hbL hξ hsupp hbc

/-- **Smooth-core compatibility for the selected output cap.** -/
theorem selectedOutputCap_coreField (M : SelectedLocalModel G φ a hm X d₀ x z u)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    {L a' b : ℝ} (ha : (selectedEndModel M 0).start < a') (hbL : b ≤ L) {ξ : ℂ → Fibre}
    (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface)
    (hsupp : tsupport ξ ⊆ (Rh).strip 0 '' (Icc (-b) (-a') ×ˢ Icc (0 : ℝ) 1))
    (hbc : ∀ k w, w ∈ d₀.val.side k →
      ξ w ∈ GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide k w) :
    ContDiffOn ℝ ∞ (fun w ↦ (selectedEndModel M 0).C ((Rh).chartCoordinate 0 w) (ξ w))
        (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hm)).surface ∧
      (∃ C : Set ℂ, IsCompact C ∧ C ⊆ (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hm)).surface ∧
        tsupport (fun w ↦ (selectedEndModel M 0).C ((Rh).chartCoordinate 0 w) (ξ w)) ⊆ C) ∧
      ∀ k w, w ∈ (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hm)).side k →
        (selectedEndModel M 0).C ((Rh).chartCoordinate 0 w) (ξ w) ∈ outputCapPlanes (Rh) γ L k w :=
  outputCap_coreField (Rh) (selectedEndModel M 0) γ ha hbL hξ hsupp hbc

end Selected

end JainFirst.Unconditional.Polygon.Caps
