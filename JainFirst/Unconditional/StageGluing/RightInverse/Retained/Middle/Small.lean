module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Compact
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Tube
public import JainFirst.Unconditional.StageGluing.Frames.Neck.HeightNeck
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground

/-!
# Middle comparison (package C2), part 5: the straightened preglue is `C¹`-small on the middle patch

At a stage `s ≠ ∅`, for axes with the stage Hamiltonian: for every `η > 0` and all large neck
lengths `R`, the raw coordinates `p_R` of the straightened literal preglue satisfy, on the middle
patch `|z.1| < 7R/16` of the closed strip, `‖p_R(z) - c‖ ≤ η` (`c` the straightened middle chord
point) and, at interior points, `‖Dp_R(z)‖ ≤ η` (`eventually_rawCore_small`).

* Window `|z.1| ≤ 1`: `preglueNeck_dist_of_height` (values) and
  `straightened_fderivWithin_le_of_tube` with the bound `C e^{-κR}` of
  `exists_weightedPhysicalPreglue` (derivative), exactly as in `preglueNeck_C1_of_height`.
* Plateaus `1 < |z.1| < 7R/16`: the straightened preglue is the translated straightened strip
  (`FullPhysicalPreglue`, sixth and seventh clauses), at distance `≥ 9R/16` from the ends, where the
  tail estimates `exists_matchingTailC1` in the selected chart give `C¹`-smallness of the raw
  coordinates (`eventually_rawOf_small`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (chartSymmRaw chartSymmRaw_contDiffOn
  exists_chartSymmRaw_fderiv_bound straightened_fderivWithin_le_of_tube preglueNeck_dist_of_height
  physicalPreglue_of_originalConstruction)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false


/-- Raw coordinates of a compactified strip map. -/
def rawOf {E : Type} (y : C(ChordInterval × ChordInterval, Dart E → UnitSphere)) (z : ℝ × ℝ) :
    Dart E → Fin 3 → ℝ :=
  fun d ↦ ofLp (stripMap y z d : Vec3)

theorem norm_rawPoint_sub_le {E : Type} [Fintype E] (x c : Dart E → UnitSphere) :
    ‖rawPoint x - rawPoint c‖ ≤ dist x c := by
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun d ↦ ?_
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun i ↦ ?_
  calc ‖(rawPoint x - rawPoint c) d i‖ = ‖((x d : Vec3) - (c d : Vec3)) i‖ := rfl
    _ ≤ ‖(x d : Vec3) - (c d : Vec3)‖ := PiLp.norm_apply_le _ i
    _ = dist (x d) (c d) := (dist_eq_norm _ _).symm
    _ ≤ dist x c := dist_le_pi_dist x c d

/-- **Tail smallness of raw coordinates.** A strip map whose chart representative in a chart
centred at `c` has `C¹` size `≤ ρ → 0` along a filter of longitudinal coordinates has raw
coordinates `C¹`-close to those of `c` there. -/
theorem eventually_rawOf_small {E : Type} [Fintype E] (χ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) {c : Dart E → UnitSphere}
    (hc : c ∈ χ.source) (h0 : χ c = 0) (y : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞ (stripMap y) Floer.closedStrip)
    {l : Filter ℝ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ l (𝓝 0))
    (hprof : ∀ᶠ x in l, ∀ t ∈ Icc (0 : ℝ) 1, stripMap y (x, t) ∈ χ.source ∧
      ‖χ (stripMap y (x, t))‖ + ‖fderivWithin ℝ (χ ∘ stripMap y) Floer.closedStrip (x, t)‖ ≤ ρ x) :
    ∀ η > (0 : ℝ), ∀ᶠ x in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖rawOf y (x, t) - rawPoint c‖ ≤ η ∧
      (t ∈ Ioo (0 : ℝ) 1 → ‖fderiv ℝ (rawOf y) (x, t)‖ ≤ η) := by
  intro η hη
  have h0T : (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ∈ χ.target := h0 ▸ χ.map_source hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 χ.open_target 0 h0T
  have hClosed : closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (r / 2) ⊆ χ.target :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨N, hN⟩ := exists_chartSymmRaw_fderiv_bound χ hClosed
  have hsym0 : chartSymmRaw χ 0 = rawPoint c := by
    funext d
    change ofLp ((χ.symm 0) d : Vec3) = ofLp ((c d : Vec3))
    have hl : χ.symm (χ c) = c := χ.left_inv hc
    rw [← h0, hl]
  have hcont : ContinuousAt (chartSymmRaw χ) 0 :=
    (chartSymmRaw_contDiffOn χ).continuousOn.continuousAt (χ.open_target.mem_nhds h0T)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 hcont η hη
  let ε' := min (min (r / 2) (δ₁ / 2)) (η / (max N 0 + 1))
  have hN0 : 0 < max N 0 + 1 := by have := le_max_right N 0; linarith
  have hε' : 0 < ε' := lt_min (lt_min (half_pos hr) (half_pos hδ₁)) (div_pos hη hN0)
  filter_upwards [hprof, hρ.eventually (gt_mem_nhds hε')] with x hx hρx t ht
  obtain ⟨hsrc, hb⟩ := hx t ht
  have hv : ‖χ (stripMap y (x, t))‖ < ε' := by
    linarith [norm_nonneg (fderivWithin ℝ (χ ∘ stripMap y) Floer.closedStrip (x, t))]
  have hd : ‖fderivWithin ℝ (χ ∘ stripMap y) Floer.closedStrip (x, t)‖ < ε' := by
    linarith [norm_nonneg (χ (stripMap y (x, t)))]
  have hraw (z : ℝ × ℝ) (hz : stripMap y z ∈ χ.source) :
      rawOf y z = chartSymmRaw χ (χ (stripMap y z)) := by
    funext d
    change ofLp (stripMap y z d : Vec3) = ofLp ((χ.symm (χ (stripMap y z))) d : Vec3)
    have hl : χ.symm (χ (stripMap y z)) = stripMap y z := χ.left_inv hz
    rw [hl]
  refine ⟨?_, fun htI ↦ ?_⟩
  · rw [hraw _ hsrc, ← hsym0]
    have h := hδ₁' (x := χ (stripMap y (x, t))) (by
      rw [dist_zero_right]
      exact hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)) |>.trans (half_lt_self hδ₁))
    rw [dist_eq_norm] at h
    exact h.le
  · have hzO : (x, t) ∈ Floer.openStrip := htI
    have hW : IsOpen (Floer.openStrip ∩ stripMap y ⁻¹' χ.source) :=
      (hy.continuousOn.mono (fun _ h ↦ Ioo_subset_Icc_self h)).isOpen_inter_preimage isOpen_openStrip
        χ.open_source
    have hev : rawOf y =ᶠ[𝓝 (x, t)] chartSymmRaw χ ∘ (χ ∘ stripMap y) := by
      filter_upwards [hW.mem_nhds ⟨hzO, hsrc⟩] with z hz
      exact hraw z hz.2
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞ (stripMap y) (x, t) :=
      hy.contMDiffAt (closedStrip_mem_nhds_of_open hzO)
    have h2 := (χ.contMDiffOn _ hsrc).contMDiffAt (χ.open_source.mem_nhds hsrc)
    have hχy : DifferentiableAt ℝ (χ ∘ stripMap y) (x, t) :=
      ((h2.comp (x, t) h1).contDiffAt).differentiableAt (by simp)
    have hT : χ (stripMap y (x, t)) ∈ closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (r / 2) :=
      mem_closedBall_zero_iff.2 (hv.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hS : DifferentiableAt ℝ (chartSymmRaw χ) (χ (stripMap y (x, t))) :=
      ((chartSymmRaw_contDiffOn χ).contDiffAt (χ.open_target.mem_nhds (hClosed hT))).differentiableAt
        (by simp)
    rw [hev.fderiv_eq, fderiv_comp (x, t) hS hχy,
      ← fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_open hzO)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ (chartSymmRaw χ) (χ (stripMap y (x, t)))‖ *
          ‖fderivWithin ℝ (χ ∘ stripMap y) Floer.closedStrip (x, t)‖
        ≤ max N 0 * (η / (max N 0 + 1)) :=
          mul_le_mul ((hN _ hT).trans (le_max_left _ _)) (hd.le.trans (min_le_right _ _))
            (norm_nonneg _) (le_max_right _ _)
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ hN0]
          nlinarith [le_max_right N 0]

/-- The raw straightened preglue core of an original construction. -/
def rawCore {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (h : OriginalConstruction G φ P s input middle output u v R m) (a : Dart E → Vec3) :
    ℝ × ℝ → Dart E → Fin 3 → ℝ :=
  rawOf ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a)

/-- The straightened preglue left of the window is the translated straightened strip `u`. -/
theorem straightened_left_eq {V E : Type} [Fintype E] {G : Graph V E}
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (a : Dart E → Vec3) (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (hp : FullPhysicalPreglue G u v R m) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip)
    (hx : z.1 ≤ -1) :
    stripMap ((FullPhysicalPreglue.core G hp).straightened a) z =
      stripMap (chordFlowStraightenedMap
        (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u) (z.1 + R, z.2) := by
  change chordFlow (mixedStageRoundData a) ((chordParameter z.2 : ChordInterval) : ℝ) 0
      (stripMap m z) =
    chordFlow A ((chordParameter z.2 : ChordInterval) : ℝ) 0 (stripMap u.map (z.1 + R, z.2))
  have hpoint : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  rw [← mixedStageCompatibleCore_chordFlow_eq a hH, hp.2.2.2.2.2.1 z hz hx, hpoint]

/-- The straightened preglue right of the window is the translated straightened strip `v`. -/
theorem straightened_right_eq {V E : Type} [Fintype E] {G : Graph V E}
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (a : Dart E → Vec3) (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (hp : FullPhysicalPreglue G u v R m) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip)
    (hx : 1 ≤ z.1) :
    stripMap ((FullPhysicalPreglue.core G hp).straightened a) z =
      stripMap (chordFlowStraightenedMap
        (sphereProductForm_isSymplectic (Dart E)).isNondegenerate v) (z.1 - R, z.2) := by
  change chordFlow (mixedStageRoundData a) ((chordParameter z.2 : ChordInterval) : ℝ) 0
      (stripMap m z) =
    chordFlow A ((chordParameter z.2 : ChordInterval) : ℝ) 0 (stripMap v.map (z.1 - R, z.2))
  have hpoint : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  rw [← mixedStageCompatibleCore_chordFlow_eq a hH, hp.2.2.2.2.2.2.1 z hz hx, hpoint]

/-- **`C¹`-smallness of the straightened preglue on the middle patch.** -/
theorem eventually_rawCore_small {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∀ η > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P s input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| < 7 * R / 16 →
          ‖rawCore h a z - rawPoint (middle.val chordStart)‖ ≤ η ∧
          (z ∈ Floer.openStrip → ‖fderiv ℝ (rawCore h a) z‖ ≤ η) := by
  intro η hη
  have hsH := heightStage_of_chord G φ P hs middle
  let χc := selectedChart G φ P hs middle
  have hω := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  -- the two tails, in the selected chart
  obtain ⟨κ', hκ', -, hTails⟩ := exists_matchingTailC1 G φ P hw hsH input middle output χc
  obtain ⟨K, -, hU, hV⟩ := hTails u v
  have hρu : Tendsto (fun x : ℝ ↦ K * Real.exp (-(κ' * x))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hκ' tendsto_id))
    simpa [Function.comp_def] using h.const_mul K
  have hρv : Tendsto (fun x : ℝ ↦ K * Real.exp (κ' * x)) atBot (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hκ' tendsto_id)
    simpa [Function.comp_def] using h.const_mul K
  have hUs := eventually_rawOf_small χc.chart χc.center_mem χc.center_zero
    (chordFlowStraightenedMap hω u) (chordFlowStraightenedMap_smooth hω u) hρu hU η hη
  have hVs := eventually_rawOf_small χc.chart χc.center_mem χc.center_zero
    (chordFlowStraightenedMap hω v) (chordFlowStraightenedMap_smooth hω v) hρv hV η hη
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hUs
  obtain ⟨X₂, hX₂⟩ := eventually_atBot.1 hVs
  -- the window
  obtain ⟨κ, hκ, -, r, -, hBall, hAll⟩ :=
    exists_weightedPhysicalPreglue G φ P hw hsH input middle output χc
  obtain ⟨C, -, hEv⟩ := hAll u v
  obtain ⟨N, hN⟩ := exists_chartSymmRaw_fderiv_bound χc.chart hBall
  have hdecay : Tendsto (fun R : ℝ ↦ C * Real.exp (-(κ * R))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hκ tendsto_id))
    simpa [Function.comp_def] using h.const_mul C
  have hN0 : 0 < max N 0 + 1 := by have := le_max_right N 0; linarith
  filter_upwards [hEv, hdecay.eventually (gt_mem_nhds (div_pos hη hN0)),
    preglueNeck_dist_of_height G φ P hs input middle output u v a hH η hη,
    eventually_ge_atTop (16 / 9 * max X₁ (-X₂))] with R hR hRdec hRdist hRX
  intro m h z hz hz7
  have hp := h.physical G φ P
  have hX : max X₁ (-X₂) ≤ 9 * R / 16 := by linarith
  rcases le_or_gt |z.1| 1 with hz1 | hz1
  · refine ⟨(norm_rawPoint_sub_le _ _).trans (hRdist m h z hz hz1), fun hzO ↦ ?_⟩
    obtain ⟨m₀, e, hm₀, hEta, hMaps, hPhys, hWin, -⟩ := hR
    have hm := physicalPreglue_of_originalConstruction G φ P hs h
    have hb := straightened_fderivWithin_le_of_tube G a hH hp χc.chart _ hBall hN hEta hMaps
      (fun w hw ↦ ((hm.1 hw.2).trans (hm₀.1 hw.2).symm).trans (hPhys w hw))
      (fun w hw ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hWin w hw)) z hz hz1
    rw [← fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_open hzO)]
    refine hb.trans ?_
    calc max N 0 * max (C * Real.exp (-(κ * R))) 0 ≤ max N 0 * (η / (max N 0 + 1)) :=
          mul_le_mul_of_nonneg_left (max_le hRdec.le (div_pos hη hN0).le) (le_max_right _ _)
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ hN0]
          nlinarith [le_max_right N 0]
  · rcases lt_abs.1 hz1 with hpos | hneg
    · -- right plateau
      have hx : 1 ≤ z.1 := hpos.le
      have hval (z' : ℝ × ℝ) (hz' : z' ∈ Floer.closedStrip) (hx' : 1 ≤ z'.1) :
          rawCore h a z' = rawOf (chordFlowStraightenedMap hω v) (z'.1 - R, z'.2) := by
        funext d
        change ofLp (stripMap ((FullPhysicalPreglue.core G hp).straightened a) z' d : Vec3) = _
        rw [straightened_right_eq a hH hp hz' hx']
        rfl
      have hxl : z.1 - R ≤ X₂ := by
        have := (abs_lt.1 hz7).2
        linarith [le_max_right X₁ (-X₂)]
      obtain ⟨hv0, hv1⟩ := hX₂ (z.1 - R) hxl z.2 hz
      refine ⟨(hval z hz hx) ▸ hv0, fun hzO ↦ ?_⟩
      have hgerm : rawCore h a =ᶠ[𝓝 z]
          fun z' ↦ rawOf (chordFlowStraightenedMap hω v) (z' + (-R, 0)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hpos,
          closedStrip_mem_nhds_of_open hzO] with z' hz'1 hz'S
        rw [hval z' hz'S (le_of_lt hz'1)]
        congr 1
        ext <;> simp [sub_eq_add_neg]
      rw [hgerm.fderiv_eq, fderiv_comp_add_right]
      have hpt : z + (-R, 0) = (z.1 - R, z.2) := by ext <;> simp [sub_eq_add_neg]
      rw [hpt]
      exact hv1 hzO
    · -- left plateau
      have hx : z.1 < -1 := by linarith
      have hval (z' : ℝ × ℝ) (hz' : z' ∈ Floer.closedStrip) (hx' : z'.1 ≤ -1) :
          rawCore h a z' = rawOf (chordFlowStraightenedMap hω u) (z'.1 + R, z'.2) := by
        funext d
        change ofLp (stripMap ((FullPhysicalPreglue.core G hp).straightened a) z' d : Vec3) = _
        rw [straightened_left_eq a hH hp hz' hx']
        rfl
      have hxl : X₁ ≤ z.1 + R := by
        have := (abs_lt.1 hz7).1
        linarith [le_max_left X₁ (-X₂)]
      obtain ⟨hu0, hu1⟩ := hX₁ (z.1 + R) hxl z.2 hz
      refine ⟨(hval z hz hx.le) ▸ hu0, fun hzO ↦ ?_⟩
      have hgerm : rawCore h a =ᶠ[𝓝 z]
          fun z' ↦ rawOf (chordFlowStraightenedMap hω u) (z' + (R, 0)) := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx,
          closedStrip_mem_nhds_of_open hzO] with z' hz'1 hz'S
        rw [hval z' hz'S (le_of_lt hz'1)]
        congr 1
        ext <;> simp
      rw [hgerm.fderiv_eq, fderiv_comp_add_right]
      have hpt : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
      rw [hpt]
      exact hu1 hzO

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
