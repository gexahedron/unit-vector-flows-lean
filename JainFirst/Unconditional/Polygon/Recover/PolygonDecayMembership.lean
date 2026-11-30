module

public import JainFirst.Unconditional.Polygon.Centre.EndMaps
public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.NativeInterface.PolygonCompactSurfaceCore
import all JainFirst.NativeInterface.PolygonEndSobolevInsertion
import all JainFirst.NativeInterface.PolygonSmoothCore

/-!
# Weighted membership of decaying smooth sections of a polygon (package R2, step (2d))

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8h–8i (the weighted Sobolev
completion `W^{1,p}_δ` of sections over a polygon with strip-like ends; a smooth section with the
boundary conditions whose value and first derivatives decay on every end, in the cylindrical
coordinates, at a rate larger than the weight lies in the completion); McDuff–Salamon,
*J-holomorphic curves and symplectic topology*, Appendix B (cutoff decomposition into a compactly
supported part and end parts).

* `exists_polygonW1p_of_end_decay`: let `D` be a polygon perturbation with a valid cylindrical
  Sobolev datum `S` at weight `δ` whose ends are the affine charts of `R`. A section `ξ`, smooth on
  the punctured closed surface, with `ξ ∈ F i` on the side `i`, whose first jet in the end
  coordinates `(ξ ∘ e_i, ∂_s (ξ ∘ e_i), ∂_t (ξ ∘ e_i))` is bounded by `C e^{-rate |s|}` far on each
  end, with `δ < rate`, is represented by an element of `PolygonW1p S d F p` (`p < ∞`) with exactly
  its weighted jet.

Proof: the exact partition `ξ = bodyCutoff • ξ + ∑ᵢ endCutoff i • ξ` of the end partition `R`
(`AffineEndRadii.bodyCutoff`). The body part has compact support in the surface
(`exists_polygonW1p_of_compactSurface`). The end part `i` is the insertion
(`PolygonEndLocalization.writeEndW1p`, frame `χ_c • id`) of the strip field
`χ_{c-1} • (ξ ∘ e_i)`, which lies in the growing strip completion by
`Native.StripAnalysis.exists_stripW1p_of_exp_decay`. The pieces are added in
`polygonSmoothRepresented`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The strip cutoff vanishes near a point of smaller signed length. -/
theorem stripTailModelCutoff_eventuallyEq_zero (out : Bool) (c : ℝ) {q : Point}
    (hq : signedStripTailLength out q < c) :
    stripTailModelCutoff out c =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
  filter_upwards [(isOpen_lt (contDiff_signedStripTailLength out).continuous
    continuous_const).mem_nhds hq] with q' hq'
  exact stripTailModelCutoff_eq_zero out c (le_of_lt hq')

/-- The strip field `χ_c • (ξ ∘ e_i)` is smooth on the closed strip (`0 < c`). -/
theorem contDiffOn_endStripField (D : Perturbation (form := form) d) (i : Fin (n + 1))
    {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface) {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ ∞ (fun q ↦ stripTailModelCutoff (decide (i = 0)) c q •
      ξ ((D.endChart i).toFun q)) closedStrip := by
  intro q hq
  have hχ := contDiff_stripTailModelCutoff (decide (i = 0)) c
  have hlen := Centre.signedEndLength_eq_signedStripTailLength i q
  by_cases hpos : 0 < signedEndLength i q
  · have hT : endHalfStrip (decide (i = 0)) ∈ 𝓝[closedStrip] q := by
      have hO : {q' : Point | 0 < signedEndLength i q'} ∈ 𝓝 q :=
        (isOpen_lt continuous_const (continuous_signedEndLength i)).mem_nhds hpos
      filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with q' h1 h2
      exact (mem_endHalfStrip_iff_signedEndLength i).2 ⟨h1.le, h2⟩
    have hqT : q ∈ endHalfStrip (decide (i = 0)) :=
      (mem_endHalfStrip_iff_signedEndLength i).2 ⟨hpos.le, hq⟩
    have hcomp : ContDiffOn ℝ ∞ (ξ ∘ (D.endChart i).toFun) (endHalfStrip (decide (i = 0))) :=
      hξ.comp (D.endChart i).smooth (D.endChart i).mapsTo_surface
    exact hχ.contDiffAt.contDiffWithinAt.smul
      ((hcomp q hqT).mono_of_mem_nhdsWithin hT)
  · have hzero : (fun q' ↦ stripTailModelCutoff (decide (i = 0)) c q' •
        ξ ((D.endChart i).toFun q')) =ᶠ[𝓝 q] fun _ ↦ (0 : V) := by
      have hlt : signedStripTailLength (decide (i = 0)) q < c := by
        rw [← hlen]
        linarith [not_lt.1 hpos]
      filter_upwards [stripTailModelCutoff_eventuallyEq_zero (decide (i = 0)) c hlt]
        with q' hq'
      rw [hq', zero_smul]
    exact (contDiffWithinAt_const (c := (0 : V))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds hzero) (hzero.self_of_nhds)

/-- Decay of the strip field `χ_c • (ξ ∘ e_i)` on the whole closed strip from decay of the end
jet of `ξ` on the end half-strip. -/
theorem endStripField_decay (D : Perturbation (form := form) d) (i : Fin (n + 1))
    {ξ : ℂ → V} {c rate C R₀ : ℝ} (hC : 0 ≤ C)
    (hdec : ∀ q ∈ endHalfStrip (decide (i = 0)), R₀ ≤ |q.1| →
      ‖(ξ ((D.endChart i).toFun q),
        fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (1, 0),
        fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (0, 1))‖ ≤
          C * Real.exp (-(rate * |q.1|))) :
    let ζ := fun q ↦ stripTailModelCutoff (decide (i = 0)) c q • ξ ((D.endChart i).toFun q)
    ∀ z ∈ closedStrip, max R₀ (|c| + 2) ≤ |z.1| →
      ‖(ζ z, fderivWithin ℝ ζ closedStrip z (1, 0), fderivWithin ℝ ζ closedStrip z (0, 1))‖ ≤
        C * Real.exp (-(rate * |z.1|)) := by
  intro ζ z hz hR
  have hR₀ : R₀ ≤ |z.1| := (le_max_left _ _).trans hR
  have hRc : |c| + 2 ≤ |z.1| := (le_max_right _ _).trans hR
  have hlenz : signedEndLength i z = |z.1| ∨ signedEndLength i z = -|z.1| := by
    unfold signedEndLength
    split_ifs
    · rcases le_or_gt 0 z.1 with h | h
      · right; rw [abs_of_nonneg h]
      · left; rw [abs_of_neg h]
    · rcases le_or_gt 0 z.1 with h | h
      · left; rw [abs_of_nonneg h]
      · right; rw [abs_of_neg h, neg_neg]
  have hc_le : c ≤ |c| := le_abs_self c
  rcases hlenz with hlen | hlen
  · -- deep on the end: `ζ = ξ ∘ e` near `z`
    have hO : {q' : Point | c + 1 < signedEndLength i q'} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (continuous_signedEndLength i)).mem_nhds (by
        show c + 1 < signedEndLength i z
        rw [hlen]; linarith)
    have heq : ζ =ᶠ[𝓝 z] ξ ∘ (D.endChart i).toFun := by
      filter_upwards [hO] with q' hq'
      have h1 : stripTailModelCutoff (decide (i = 0)) c q' = 1 := by
        apply stripTailModelCutoff_eq_one
        rw [← Centre.signedEndLength_eq_signedStripTailLength]
        exact hq'.le
      simp only [ζ, h1, one_smul, Function.comp_apply]
    have heqW : ζ =ᶠ[𝓝[closedStrip] z] ξ ∘ (D.endChart i).toFun := heq.filter_mono nhdsWithin_le_nhds
    have hzT : z ∈ endHalfStrip (decide (i = 0)) :=
      (mem_endHalfStrip_iff_signedEndLength i).2 ⟨by rw [hlen]; exact abs_nonneg _, hz⟩
    rw [Filter.EventuallyEq.fderivWithin_eq heqW heq.self_of_nhds, heq.self_of_nhds]
    exact hdec z hzT hR₀
  · -- on the other side: `ζ = 0` near `z`
    have hlt : signedStripTailLength (decide (i = 0)) z < c := by
      rw [← Centre.signedEndLength_eq_signedStripTailLength, hlen]
      have : 0 ≤ |c| := abs_nonneg c
      linarith [abs_nonneg z.1, neg_abs_le c]
    have heq : ζ =ᶠ[𝓝 z] fun _ ↦ (0 : V) := by
      filter_upwards [stripTailModelCutoff_eventuallyEq_zero (decide (i = 0)) c hlt]
        with q' hq'
      simp only [ζ, hq', zero_smul]
    have heqW : ζ =ᶠ[𝓝[closedStrip] z] fun _ ↦ (0 : V) := heq.filter_mono nhdsWithin_le_nhds
    rw [Filter.EventuallyEq.fderivWithin_eq heqW heq.self_of_nhds, heq.self_of_nhds, fderivWithin_const_apply]
    refine le_trans (le_of_eq ?_) (by positivity)
    simp

/-- **One end part.** The end part `endCutoff c i • ξ` of a smooth section whose end jet decays
at a rate larger than the weight lies in the completion. -/
theorem exists_polygonW1p_endPart (D : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
    (hS : S.Valid d) (hCyl : CylindricalOnEnds D S δ) (R : AffineEndRadii d hn) (i : Fin (n + 1))
    (hEnd : EqOn (D.endChart i).toFun (R.chart i).toFun (endHalfStrip (decide (i = 0))))
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (side : Bool → Fin (n + 1))
    (hSide : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      (D.endChart i).toFun (s, if b then 1 else 0) ∈ d.side (side b))
    {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface) (hPlanes : ∀ j w, w ∈ d.side j → ξ w ∈ F j w)
    {c : ℝ} (hc : 1 < c) {rate C R₀ : ℝ} (hrate : δ < rate) (hC : 0 ≤ C)
    (hdec : ∀ q ∈ endHalfStrip (decide (i = 0)), R₀ ≤ |q.1| →
      ‖(ξ ((D.endChart i).toFun q),
        fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (1, 0),
        fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (0, 1))‖ ≤
          C * Real.exp (-(rate * |q.1|))) :
    ∃ b : PolygonW1p S d F p,
      (b.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d (fun z ↦ R.endCutoff c i z • ξ z) := by
  set out := decide (i = 0) with hout
  let e := (D.endChart i).toFun
  let Γ := R.chartCoordinate i
  -- the insertion frame `χ_c • id`
  obtain ⟨hB, ⟨BB, -, hBB⟩, hBzero, -⟩ := exists_bounded_stripTailCutoffFrame out
    (start := 0) (R := c) (B := 1) (by linarith) (fun _ ↦ ContinuousLinearMap.id ℝ V) contDiffOn_const
    zero_le_one (fun q _ _ ↦ by
      rw [fderiv_const_apply]
      calc ‖ContinuousLinearMap.id ℝ V‖ + ‖(0 : Point →L[ℝ] V →L[ℝ] V)‖ ≤ 1 + 0 :=
            add_le_add ContinuousLinearMap.norm_id_le (le_of_eq ContinuousLinearMap.opNorm_zero)
        _ = 1 := add_zero 1)
  set B : Point → V →L[ℝ] V := fun q ↦ stripTailModelCutoff out c q • ContinuousLinearMap.id ℝ V
    with hBdef
  have hc0 : 0 < c := by linarith
  have hZ : ∀ q ∈ closedStrip, signedEndLength i q ≤ c → B q = 0 := fun q _ hq ↦
    hBzero q ((Centre.signedEndLength_eq_signedStripTailLength i q) ▸ hq)
  -- the strip planes and the strip field
  let Q : Bool → ℝ → Submodule ℝ V := fun b s ↦ F (side b) (e (s, if b then 1 else 0))
  have hPlane : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip out →
      MapsTo (B (s, if b then 1 else 0)) (Q b s) (F (side b) (e (s, if b then 1 else 0))) := by
    intro b s _ v hv
    exact (F (side b) _).smul_mem _ hv
  let ζ : Point → V := fun q ↦ stripTailModelCutoff out (c - 1) q • ξ (e q)
  have hζ : ContDiffOn ℝ ∞ ζ closedStrip :=
    contDiffOn_endStripField D i hξ (by linarith)
  have hζplanes : ∀ s, ζ (s, 0) ∈ Q false s ∧ ζ (s, 1) ∈ Q true s := by
    have key : ∀ b : Bool, ∀ s, ζ (s, if b then 1 else 0) ∈ Q b s := by
      intro b s
      by_cases hχ : stripTailModelCutoff out (c - 1) (s, if b then 1 else 0) = 0
      · change stripTailModelCutoff out (c - 1) _ • _ ∈ _
        rw [hχ, zero_smul]
        exact (Q b s).zero_mem
      · have hlen : c - 1 < signedEndLength i (s, if b then 1 else 0) := by
          rw [Centre.signedEndLength_eq_signedStripTailLength]
          exact lt_of_not_ge fun h ↦ hχ (stripTailModelCutoff_eq_zero _ _ h)
        have hmem : (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip out := by
          refine (mem_endHalfStrip_iff_signedEndLength i).2 ⟨by linarith, ?_⟩
          cases b <;> simp [closedStrip]
        exact (F (side b) _).smul_mem _ (hPlanes _ _ (hSide b s hmem))
    exact fun s ↦ ⟨key false s, key true s⟩
  obtain ⟨v, hv⟩ := exists_stripW1p_of_exp_decay hrate Q p hp ζ hζ hζplanes
    (endStripField_decay D i hC hdec)
  -- the inserted element
  let w := writeEndW1p D R i hEnd hS hCyl p F Q B hB BB hBB hc0 hZ side hSide hPlane v
  refine ⟨w, ?_⟩
  have hw := writeEndW1p_ae D R i hEnd hS hCyl p F Q B hB BB hBB hc0 hZ side hSide hPlane v
  have hvΓ := Centre.ae_endImage_of_ae_strip D R i hS hCyl hEnd hv
  filter_upwards [hw, hvΓ, ae_mem_polygonOpenDisc S] with z hz hzΓ hzo
  rw [hz]
  have hzs : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hzo
  -- the inserted section agrees with `endCutoff c i • ξ` on the surface
  have hagree : EqOn (d.surface.indicator (fun w ↦ B (Γ w) (ζ (Γ w))))
      (fun w ↦ R.endCutoff c i w • ξ w) d.surface := by
    intro y hy
    show d.surface.indicator (fun w ↦ B (Γ w) (ζ (Γ w))) y = R.endCutoff c i y • ξ y
    rw [indicator_of_mem hy, Centre.endCutoff_eq_stripTailModelCutoff]
    change (stripTailModelCutoff out c (Γ y) • ContinuousLinearMap.id ℝ V)
      (stripTailModelCutoff out (c - 1) (Γ y) • ξ (e (Γ y))) = _
    by_cases hχ : stripTailModelCutoff out c (Γ y) = 0
    · rw [hχ, zero_smul, zero_smul, zero_apply]
    · have hlen : c < signedEndLength i (Γ y) := by
        rw [Centre.signedEndLength_eq_signedStripTailLength]
        exact lt_of_not_ge fun h ↦ hχ (stripTailModelCutoff_eq_zero _ _ h)
      have h1 : stripTailModelCutoff out (c - 1) (Γ y) = 1 := by
        apply stripTailModelCutoff_eq_one
        rw [← Centre.signedEndLength_eq_signedStripTailLength]
        linarith
      have hyT : Γ y ∈ endHalfStrip out :=
        (mem_endHalfStrip_iff_signedEndLength i).2
          ⟨by linarith, R.chartCoordinate_mem_closedStrip i hy⟩
      have hey : e (Γ y) = y := (hEnd hyT).trans (R.chart_chartCoordinate i hy)
      rw [h1, one_smul, hey, smul_apply, ContinuousLinearMap.id_apply]
  have hJet : weightedJet S d (d.surface.indicator (fun w ↦ B (Γ w) (ζ (Γ w)))) z =
      weightedJet S d (fun w ↦ R.endCutoff c i w • ξ w) z := by
    unfold weightedJet
    rw [fderivWithin_congr hagree (hagree hzs), hagree hzs]
  rw [← hJet, insertedSection_weightedJet D R i hEnd hCyl B hB hc0 hZ ζ hζ hzo]
  by_cases hzE : z ∈ endImage (D.endChart i)
  · rw [indicator_of_mem hzE, indicator_of_mem hzE, stripFibreJetField_apply]
    dsimp only
    rw [(hzΓ hzE).2.2]
  · rw [indicator_of_notMem hzE, indicator_of_notMem hzE]

/-- **(2d) Weighted membership of a decaying smooth section of a polygon.** -/
theorem exists_polygonW1p_of_end_decay (D : Perturbation (form := form) d) {S : SobolevData}
    {δ : ℝ} (hS : S.Valid d) (hCyl : CylindricalOnEnds D S δ) (R : AffineEndRadii d hn)
    (hEnd : ∀ i, EqOn (D.endChart i).toFun (R.chart i).toFun (endHalfStrip (decide (i = 0))))
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hSide : ∀ i, ∃ side : Bool → Fin (n + 1), ∀ b s,
      (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      (D.endChart i).toFun (s, if b then 1 else 0) ∈ d.side (side b))
    {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface) (hPlanes : ∀ j w, w ∈ d.side j → ξ w ∈ F j w)
    (hdec : ∀ i, ∃ rate C R₀ : ℝ, δ < rate ∧ ∀ q ∈ endHalfStrip (decide (i = 0)), R₀ ≤ |q.1| →
      ‖(ξ ((D.endChart i).toFun q),
        fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (1, 0),
        fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (0, 1))‖ ≤
          C * Real.exp (-(rate * |q.1|))) :
    ∃ b : PolygonW1p S d F p, (b.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ := by
  classical
  set c : ℝ := 2 with hcdef
  have hc : 1 < c := by norm_num
  have hc0 : (0 : ℝ) ≤ c := by norm_num
  let Rep := polygonSmoothRepresented S d F p
  -- the body part
  obtain ⟨K, hK, hKd, hKbody⟩ := R.exists_compact_bodyCutoff hc0
  have hbodySmooth : ContDiffOn ℝ ∞ (fun z ↦ R.bodyCutoff c z • ξ z) d.surface :=
    fun z hz ↦ (R.bodyCutoff_contDiffAt c hz).contDiffWithinAt.smul (hξ z hz)
  have hindSmooth : ContDiffOn ℝ ∞
      (d.surface.indicator (fun z ↦ R.bodyCutoff c z • ξ z)) d.surface :=
    hbodySmooth.congr fun z hz ↦ indicator_of_mem hz _
  have hindSupp : tsupport (d.surface.indicator (fun z ↦ R.bodyCutoff c z • ξ z)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    have hzs : z ∈ d.surface := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    apply hKbody z hzs
    intro h0
    apply hz
    rw [indicator_of_mem hzs, h0, zero_smul]
  obtain ⟨b₀, hb₀⟩ := exists_polygonW1p_of_compactSurface (p := p) F hS hindSmooth hK hKd hindSupp
    (fun j w hw ↦ by
      by_cases hws : w ∈ d.surface
      · rw [indicator_of_mem hws]
        exact (F j w).smul_mem _ (hPlanes j w hw)
      · rw [indicator_of_notMem hws]
        exact (F j w).zero_mem)
  have hmem₀ : (fun z ↦ R.bodyCutoff c z • ξ z, b₀) ∈ Rep := by
    refine ⟨hbodySmooth, ?_⟩
    filter_upwards [hb₀, ae_mem_polygonOpenDisc S] with z hz hzo
    rw [hz]
    have hzs : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hzo
    have hag : EqOn (d.surface.indicator (fun z ↦ R.bodyCutoff c z • ξ z))
        (fun z ↦ R.bodyCutoff c z • ξ z) d.surface := fun y hy ↦ indicator_of_mem hy _
    unfold weightedJet
    rw [fderivWithin_congr hag (hag hzs), hag hzs]
  -- the end parts
  have hmemE : ∀ i : Fin (n + 1), ∃ bi : PolygonW1p S d F p,
      (fun z ↦ R.endCutoff c i z • ξ z, bi) ∈ Rep := by
    intro i
    obtain ⟨side, hsd⟩ := hSide i
    obtain ⟨rate, C, R₀, hrate, hd⟩ := hdec i
    have hd' : ∀ q ∈ endHalfStrip (decide (i = 0)), R₀ ≤ |q.1| →
        ‖(ξ ((D.endChart i).toFun q),
          fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (1, 0),
          fderivWithin ℝ (ξ ∘ (D.endChart i).toFun) closedStrip q (0, 1))‖ ≤
            max C 0 * Real.exp (-(rate * |q.1|)) := fun q hq hR ↦
      (hd q hq hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    obtain ⟨bi, hbi⟩ := exists_polygonW1p_endPart D hS hCyl R i (hEnd i) F p hp side hsd hξ
      hPlanes hc hrate (le_max_right C 0) hd'
    exact ⟨bi, fun z hz ↦ (R.endCutoff_contDiffAt c i hz).contDiffWithinAt.smul (hξ z hz), hbi⟩
  choose bE hbE using hmemE
  have hsum : (fun z ↦ R.bodyCutoff c z • ξ z, b₀) + ∑ i, (fun z ↦ R.endCutoff c i z • ξ z, bE i) ∈
      Rep := Rep.add_mem hmem₀ (Rep.sum_mem fun i _ ↦ hbE i)
  have hfun : ((fun z ↦ R.bodyCutoff c z • ξ z, b₀) +
      ∑ i, (fun z ↦ R.endCutoff c i z • ξ z, bE i)).1 = ξ := by
    rw [Prod.fst_add, Prod.fst_sum]
    funext z
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [← Finset.sum_smul, ← add_smul, AffineEndRadii.bodyCutoff, sub_add_cancel, one_smul]
  refine ⟨((fun z ↦ R.bodyCutoff c z • ξ z, b₀) +
      ∑ i, (fun z ↦ R.endCutoff c i z • ξ z, bE i)).2, ?_⟩
  have h := hsum.2
  rw [hfun] at h
  exact h

end JainFirst.Unconditional.Polygon.Recover
