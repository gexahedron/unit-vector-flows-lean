module

public import JainFirst.Unconditional.Polygon.Caps.Excision.SelectedBody

/-!
# The end gauges of the selected centre (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9): a complex trivialization of the
glued bundle. On the end `k` of the selected polygon the literal row of `selectedDeepOperator M` is,
in the source frame `C_k` and the LITERAL target frame `T_k`, the replaced symbol
`replaceJet (sym q) J_k β_k` of Lemma 2 (`selectedDeep_collar`, export (E2)), whose `∂t` coefficient is
`complexPath P̃ J_k β_k = g J_k g⁻¹` with the conjugating frame `g = complexPathFrame P̃ J_k β_k`
(`Capping.complexPathFrame`), `P̃ := T_k ∘ Ci_k` (the end symbol's `∂t` coefficient, smooth on the
closed deep strip). The end gauge is `G_E = Â_k ∘ g⁻¹ ∘ C_k`.

* `endP`, `endJ`, `endBeta`, `endFrame`: `P̃`, `J_k`, `β_k`, `g`.
* `selectedEnd_T_eq`: on `{start < dep < a_k}` (closed strip) `T = C ∘ Jc`: the frame relation, read
  from the deep identity and the body row (E1). `selectedEnd_conj_eq`: `C⁻¹ P̃ C = Jc` there.
* `selectedEnd_jetPrincipal`: `jetPrincipal (sym q) = P̃ q` on the open deep strip.
* `selectedEnd_small`: `‖J_k‖ ‖P̃ − J_k‖ ≤ 1` beyond `a_k − 1` (closed strip), hence
  `selectedEnd_frame_isUnit`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField)

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1))

/-- The end symbol's `∂t` coefficient through the literal frames: `P̃ = T ∘ Ci`. -/
@[expose] def endP (q : Point) : Fibre →L[ℝ] Fibre :=
  (selectedEndModel M k).T q ∘L (selectedEndModel M k).Ci q

/-- The constant complex structure `J_k` of the end model. -/
@[expose] def endJ : Fibre →L[ℝ] Fibre := (selectedEndModel M k).c.principal 0

/-- The replacement cutoff `β_k` of Lemma 2. -/
@[expose] def endBeta (q : Point) : ℝ :=
  stripTailModelCutoff (decide (k = 0)) (selectedDeepDepth M k) q

/-- The conjugating frame `g = complexPathFrame P̃ J_k β_k`. -/
@[expose] def endFrame (q : Point) : Fibre →L[ℝ] Fibre :=
  complexPathFrame (endP M k q) (endJ M k) (endBeta M k q)

theorem endJ_mul_self : endJ M k * endJ M k = -1 :=
  StripTransverseModel.principal_mul_self (selectedEndModel M k).c

/-- Points of the open deep strip of end `k` lie in the interior of its end. -/
theorem mem_endInterior_of_deep {q : Point} (hq : q ∈ openStrip)
    (hl : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) :
    q ∈ endInterior k := by
  have h0 := (selectedEndModel M k).start_nonneg
  rw [mem_endInterior_iff]
  refine ⟨?_, hq⟩
  by_cases hk : k = 0
  · simp only [hk, decide_true, signedStripTailLength, ite_true] at hl ⊢
    linarith
  · simp only [hk, decide_false, signedStripTailLength, Bool.false_eq_true, ite_false] at hl ⊢
    linarith

/-- On the polygon, points of the deep part of one end are not deep in any other end, and are not
deep in their own end beyond the replacement depth when `dep ≤ a_k`. -/
theorem selectedDeepRow_eq_body {q : Point} (hq : q ∈ endInterior k)
    (ha : signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k) :
    selectedDeepRow M (((Kd).endChart k).toFun q) =
      selectedReplacementRow M (((Kd).endChart k).toFun q) := by
  refine ((selectedDeep_spec M).2.2.2.1) _ fun k' q' hq' he ↦ ?_
  by_cases hk : k' = k
  · subst hk
    have hinj := ((Kd).endChart k').inj
    have hq'' : q' = q := hinj (interior_subset (show q' ∈ interior (endHalfStrip _) from hq'))
      (interior_subset (show q ∈ interior (endHalfStrip _) from hq)) he
    rw [hq'']
    exact ha
  · exact (Set.disjoint_left.mp ((Kd).separatedEnds hk)
      ⟨q', interior_subset (show q' ∈ interior (endHalfStrip _) from hq'), rfl⟩
      ⟨q, interior_subset (show q ∈ interior (endHalfStrip _) from hq), he.symm⟩).elim

/-- The end chart maps the deep part of end `k` into the surface. -/
theorem endChart_mem_surface {q : Point} (hq : q ∈ endHalfStrip (decide (k = 0))) :
    ((Kd).endChart k).toFun q ∈ d₀.val.surface :=
  ((Kd).endChart k).mapsTo_surface hq

theorem endHalfStrip_of_deep {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) :
    q ∈ endHalfStrip (decide (k = 0)) := by
  have h0 := (selectedEndModel M k).start_nonneg
  refine ⟨?_, hq⟩
  by_cases hk : k = 0
  · simp only [hk, decide_true, signedStripTailLength, ite_true] at hl ⊢
    linarith
  · simp only [hk, decide_false, signedStripTailLength, Bool.false_eq_true, ite_false] at hl ⊢
    linarith

/-- The strip jet field of a frame on a jet with zero value slot. -/
theorem stripFibreJetField_zero_value (A : Point → Fibre →L[ℝ] Fibre) (q : Point) (b c : Fibre) :
    stripFibreJetField A q (0, b, c) = (0, A q b, A q c) := by
  simp [stripFibreJetField]

/-- **The frame relation on the open overlap**: `T = C ∘ Jc` on `{start < dep ≤ a_k}` of the open strip,
read from the deep identity of the selected end model and the body row (E1). -/
theorem selectedEnd_T_eq_open {q : Point} (hq : q ∈ openStrip)
    (hl : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) (v : Fibre) :
    (selectedEndModel M k).T q v =
      (selectedEndModel M k).C q (selectedBodyJ M (((Kd).endChart k).toFun q) v) := by
  set e := ((Kd).endChart k).toFun q with he
  have hs : e ∈ d₀.val.surface := endChart_mem_surface k
    (endHalfStrip_of_deep M k (Ioo_subset_Icc_self hq) hl)
  have hdeep := (selectedEndModel M k).deep q hq hl
  have hrow (j : Jet) : selectedReplacementRow M e j =
      j.2.2 - selectedBodyJ M e j.2.1 + selectedBodyB M e j.1 := selectedReplacementRow_apply M hs j
  -- the jet (0, b, 0)
  have hb (b : Fibre) : (selectedEndModel M k).C q b =
      -(selectedEndModel M k).T q (selectedBodyJ M e b) := by
    have h := hdeep (0, b, 0)
    rw [← he, stripFibreJetField_zero_value, map_zero, (selectedEndModel M k).sym_ds, hrow] at h
    simpa using h
  have hJJ := selectedBodyJ_mul_self M hs
  have hJv : selectedBodyJ M e (selectedBodyJ M e v) = -v := by
    have := congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) hJJ
    simpa using this
  have h1 := hb (selectedBodyJ M e v)
  rw [hJv, map_neg, neg_neg] at h1
  exact h1.symm

/-- `jetPrincipal (sym q) = P̃ q` on the open deep strip. -/
theorem selectedEnd_jetPrincipal {q : Point} (hq : q ∈ openStrip)
    (hl : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) :
    jetPrincipal ((selectedEndModel M k).sym q) = endP M k q := by
  set e := ((Kd).endChart k).toFun q with he
  have hs : e ∈ d₀.val.surface := endChart_mem_surface k
    (endHalfStrip_of_deep M k (Ioo_subset_Icc_self hq) hl)
  have hdq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    ⟨hl, Ioo_subset_Icc_self hq⟩
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h := (selectedEndModel M k).deep q hq hl (0, 0, (selectedEndModel M k).Ci q w)
  rw [stripFibreJetField_zero_value, selectedReplacementRow_apply M hs] at h
  rw [((selectedEndModel M k).C_inv q hdq w).2] at h
  simp only [map_zero, sub_zero, add_zero] at h
  rw [jetPrincipal_apply]
  simpa [endP] using h

/-- **Smallness beyond `a_k − 1`** on the open strip: `‖J_k‖ ‖P̃ − J_k‖ ≤ 1`. -/
theorem selectedEnd_small_open {q : Point} (hq : q ∈ openStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    ‖endJ M k‖ * ‖endP M k q - endJ M k‖ ≤ 1 := by
  have hs := ((selectedDeep_spec M).2.2.2.2 k).1
  have hst : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q := by
    linarith
  obtain ⟨-, hsmall⟩ := selectedDeep_collar M k q hq hl
  rw [← selectedEnd_jetPrincipal M k hq hst]
  exact (mul_le_mul_of_nonneg_left (norm_jetPrincipal_sub_le _ _) (norm_nonneg _)).trans hsmall

/-! ### Extension from the open strip to the closed strip -/

theorem closure_openStrip_inter {U : Set Point} (hU : IsOpen U) :
    Floer.closedStrip ∩ U ⊆ closure (openStrip ∩ U) := by
  have h : closure (openStrip : Set Point) = Floer.closedStrip := by
    change closure (Prod.snd ⁻¹' Ioo (0 : ℝ) 1) = Prod.snd ⁻¹' Icc 0 1
    rw [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd,
      closure_Ioo zero_ne_one]
  intro q hq
  have := hU.inter_closure ⟨hq.2, by rw [h]; exact hq.1⟩
  rwa [inter_comm] at this

/-- The deep collar beyond a depth `c ≥ start` is open. -/
theorem isOpen_depth_gt (c : ℝ) : IsOpen {q : Point | c < signedStripTailLength (decide (k = 0)) q} :=
  isOpen_lt continuous_const (contDiff_signedStripTailLength _).continuous

/-- The composite `q ↦ Jc (e q)` is continuous on the deep part of the closed strip. -/
theorem continuousOn_bodyJ_endChart :
    ContinuousOn (fun q ↦ selectedBodyJ M (((Kd).endChart k).toFun q))
      (endDeep (decide (k = 0)) (selectedEndModel M k).start) := by
  refine (selectedBody_spec M).1.continuousOn.comp (((Kd).endChart k).smooth.continuousOn.mono
    fun q hq ↦ endHalfStrip_of_deep M k hq.2 hq.1) fun q hq ↦ endChart_mem_surface k
      (endHalfStrip_of_deep M k hq.2 hq.1)

/-- **The frame relation `T = C ∘ Jc` on the closed deep strip.** -/
theorem selectedEnd_T_eq {q : Point}
    (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start) :
    (selectedEndModel M k).T q =
      (selectedEndModel M k).C q ∘L selectedBodyJ M (((Kd).endChart k).toFun q) := by
  let U := {q : Point | (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q}
  have hU : IsOpen U := isOpen_depth_gt k _
  have hD : endDeep (decide (k = 0)) (selectedEndModel M k).start = Floer.closedStrip ∩ U := by
    ext q
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  have hT : ContinuousOn (selectedEndModel M k).T (Floer.closedStrip ∩ U) := by
    rw [← hD]
    exact (selectedEndModel M k).T_smooth.continuousOn
  have hCJ : ContinuousOn (fun q ↦ (selectedEndModel M k).C q ∘L
      selectedBodyJ M (((Kd).endChart k).toFun q)) (Floer.closedStrip ∩ U) := by
    rw [← hD]
    exact (selectedEndModel M k).C_smooth.continuousOn.clm_comp (continuousOn_bodyJ_endChart M k)
  have hopen : EqOn (selectedEndModel M k).T (fun q ↦ (selectedEndModel M k).C q ∘L
      selectedBodyJ M (((Kd).endChart k).toFun q)) (openStrip ∩ U) := fun q hq ↦
    ContinuousLinearMap.ext fun v ↦ selectedEnd_T_eq_open M k hq.1 hq.2 v
  have hsub : openStrip ∩ U ⊆ Floer.closedStrip ∩ U := fun q hq ↦ ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  rw [hD] at hq
  exact hopen.of_subset_closure hT hCJ hsub (closure_openStrip_inter hU) hq

/-- `P̃ = C ∘ Jc ∘ C⁻¹` on the closed deep strip. -/
theorem endP_eq {q : Point} (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start) :
    endP M k q = (selectedEndModel M k).C q ∘L selectedBodyJ M (((Kd).endChart k).toFun q) ∘L
      (selectedEndModel M k).Ci q := by
  rw [endP, selectedEnd_T_eq M k hq]
  rfl

/-- `C⁻¹ P̃ C = Jc` on the closed deep strip. -/
theorem endP_conj {q : Point} (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start)
    (v : Fibre) : (selectedEndModel M k).Ci q (endP M k q ((selectedEndModel M k).C q v)) =
      selectedBodyJ M (((Kd).endChart k).toFun q) v := by
  rw [endP_eq M k hq]
  simp only [ContinuousLinearMap.comp_apply, ((selectedEndModel M k).C_inv q hq _).1]

/-- `P̃² = −1` on the closed deep strip. -/
theorem endP_mul_self {q : Point} (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start) :
    endP M k q * endP M k q = -1 := by
  have hs : ((Kd).endChart k).toFun q ∈ d₀.val.surface :=
    endChart_mem_surface k (endHalfStrip_of_deep M k hq.2 hq.1)
  have hJJ : ∀ w, selectedBodyJ M (((Kd).endChart k).toFun q)
      (selectedBodyJ M (((Kd).endChart k).toFun q) w) = -w := fun w ↦ by
    simpa using congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T w) (selectedBodyJ_mul_self M hs)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have key : endP M k q (endP M k q v) = -v := by
    rw [endP_eq M k hq]
    simp only [ContinuousLinearMap.comp_apply, ((selectedEndModel M k).C_inv q hq _).1, hJJ, map_neg,
      ((selectedEndModel M k).C_inv q hq _).2]
  simpa using key

/-! ### The conjugating frame beyond `a_k − 1` -/

theorem start_lt_of_collar {q : Point}
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q := by
  have hs := ((selectedDeep_spec M).2.2.2.2 k).1
  linarith

/-- The collar region beyond `a_k − 1` of the closed strip lies in the deep strip. -/
theorem endDeep_of_collar {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
  ⟨start_lt_of_collar M k hl, hq⟩

theorem continuousOn_endP :
    ContinuousOn (endP M k) (endDeep (decide (k = 0)) (selectedEndModel M k).start) :=
  (selectedEndModel M k).T_smooth.continuousOn.clm_comp (selectedEndModel M k).Ci_smooth.continuousOn

theorem contDiffOn_endP :
    ContDiffOn ℝ ∞ (endP M k) (endDeep (decide (k = 0)) (selectedEndModel M k).start) :=
  (selectedEndModel M k).T_smooth.clm_comp (selectedEndModel M k).Ci_smooth

/-- **Smallness beyond `a_k − 1` on the closed strip.** -/
theorem selectedEnd_small {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    ‖endJ M k‖ * ‖endP M k q - endJ M k‖ ≤ 1 := by
  have hU : IsOpen {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p} :=
    isOpen_depth_gt k _
  have hs := ((selectedDeep_spec M).2.2.2.2 k).1
  have h1 : closure (openStrip ∩
      {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p}) ⊆
      Floer.closedStrip ∩
        {p : Point | selectedDeepDepth M k - 1 ≤ signedStripTailLength (decide (k = 0)) p} :=
    closure_minimal (fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1,
      le_of_lt (show selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p from hp.2)⟩)
      ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le continuous_const (contDiff_signedStripTailLength _).continuous))
  have hcl : closure (openStrip ∩
      {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p}) ⊆
      endDeep (decide (k = 0)) (selectedEndModel M k).start := by
    intro p hp
    obtain ⟨hpc, hpd⟩ := h1 hp
    have hpd' : selectedDeepDepth M k - 1 ≤ signedStripTailLength (decide (k = 0)) p := hpd
    exact ⟨show (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) p by linarith,
      hpc⟩
  have hf : ContinuousOn (fun p ↦ ‖endJ M k‖ * ‖endP M k p - endJ M k‖)
      (closure (openStrip ∩
        {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p})) :=
    (continuousOn_const.mul ((continuousOn_endP M k).sub continuousOn_const).norm).mono hcl
  exact le_on_closure (fun p (hp : p ∈ openStrip ∩
      {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p}) ↦
    selectedEnd_small_open M k hp.1 hp.2) hf continuousOn_const
    (closure_openStrip_inter hU ⟨hq, hl⟩)

theorem endBeta_mem (q : Point) : 0 ≤ endBeta M k q ∧ endBeta M k q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- **The conjugating frame is invertible beyond `a_k − 1`.** -/
theorem endFrame_isUnit {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    IsUnit (endFrame M k q) :=
  (isUnit_complexPathFrame_and_norm_inverse_le (endJ_mul_self M k) (endBeta_mem M k q).1
    (endBeta_mem M k q).2 (selectedEnd_small M k hq hl)).1

/-- The replaced `∂t` coefficient `P' = g J g⁻¹`. -/
@[expose] def endPrincipal (q : Point) : Fibre →L[ℝ] Fibre :=
  complexPath (endP M k q) (endJ M k) (endBeta M k q)

theorem endPrincipal_eq (q : Point) :
    endPrincipal M k q = endFrame M k q * endJ M k * Ring.inverse (endFrame M k q) := rfl

/-- Before the collar the replaced coefficient is the original one. -/
theorem endPrincipal_of_le {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q)
    (ha : signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k) :
    endPrincipal M k q = endP M k q := by
  have hb : endBeta M k q = 0 := stripTailModelCutoff_eq_zero _ _ ha
  have hu := endFrame_isUnit M k hq hl
  rw [endFrame, hb] at hu
  rw [endPrincipal, hb]
  exact complexPath_zero (endP_mul_self M k (endDeep_of_collar M k hq hl)) (endJ_mul_self M k) hu

/-- Beyond the collar the replaced coefficient is `J_k` and the frame is `2 J_k`. -/
theorem endFrame_of_ge {q : Point}
    (ha : selectedDeepDepth M k + 1 ≤ signedStripTailLength (decide (k = 0)) q) :
    endFrame M k q = (2 : ℝ) • endJ M k := by
  have hb : endBeta M k q = 1 := stripTailModelCutoff_eq_one _ _ ha
  rw [endFrame, hb, complexPathFrame]
  norm_num

/-- **The replaced coefficient is the `∂t` coefficient of the selected deep symbol** beyond `a_k − 1`
on the open strip (E2). -/
theorem jetPrincipal_selectedDeepSymbol {q : Point} (hq : q ∈ openStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    jetPrincipal (selectedDeepSymbol M k q) = endPrincipal M k q := by
  obtain ⟨hsym, -⟩ := selectedDeep_collar M k q hq hl
  rw [hsym, jetPrincipal_replaceJet, selectedEnd_jetPrincipal M k hq (start_lt_of_collar M k hl)]
  rfl

/-! ### The end gauge -/

/-- The base point `q*` of end `k`: depth `a_k − 1/2`, `t = 1/2`. -/
@[expose] def endStar : Point :=
  (if k = 0 then -(selectedDeepDepth M k - 1 / 2) else selectedDeepDepth M k - 1 / 2, 1 / 2)

theorem endStar_depth :
    signedStripTailLength (decide (k = 0)) (endStar M k) = selectedDeepDepth M k - 1 / 2 := by
  by_cases hk : k = 0 <;> simp [endStar, signedStripTailLength, hk]

theorem endStar_mem_openStrip : endStar M k ∈ openStrip := by
  change (endStar M k).2 ∈ Ioo (0 : ℝ) 1
  simp only [endStar]
  norm_num

theorem endStar_collar :
    selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) (endStar M k) := by
  rw [endStar_depth]
  linarith

theorem endStar_deep : endStar M k ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
  endDeep_of_collar M k (Ioo_subset_Icc_self (endStar_mem_openStrip M k)) (endStar_collar M k)

/-- The base frame `Â_k = G_P (e q*) ∘ Ci q* ∘ g q*`, complex-linear for `J_k`. -/
@[expose] def endHat : Fibre →L[ℝ] (Fin (Fintype.card Dt) → ℂ) :=
  selectedBodyGauge M (((Kd).endChart k).toFun (endStar M k)) ∘L
    (selectedEndModel M k).Ci (endStar M k) ∘L endFrame M k (endStar M k)

theorem endFrame_endStar : endFrame M k (endStar M k) = endP M k (endStar M k) + endJ M k := by
  have hb : endBeta M k (endStar M k) = 0 :=
    stripTailModelCutoff_eq_zero _ _ (by rw [endStar_depth]; linarith)
  rw [endFrame, hb, complexPathFrame]
  simp

/-- **`Â_k` is complex-linear**: `Â_k ∘ J_k = I • Â_k`. -/
theorem endHat_complex (v : Fibre) :
    endHat M k (endJ M k v) = Complex.I • endHat M k v := by
  have hq := endStar_deep M k
  have hs : ((Kd).endChart k).toFun (endStar M k) ∈ d₀.val.surface :=
    endChart_mem_surface k (endHalfStrip_of_deep M k hq.2 hq.1)
  have hPP := congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) (endP_mul_self M k hq)
  have hJJ := congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) (endJ_mul_self M k)
  have hgJ : endFrame M k (endStar M k) (endJ M k v) =
      endP M k (endStar M k) (endFrame M k (endStar M k) v) := by
    rw [endFrame_endStar]
    simp only [add_apply, map_add]
    change endP M k (endStar M k) (endJ M k v) + (endJ M k * endJ M k) v =
      (endP M k (endStar M k) * endP M k (endStar M k)) v + endP M k (endStar M k) (endJ M k v)
    rw [endJ_mul_self, endP_mul_self M k hq]
    abel
  change selectedBodyGauge M _ ((selectedEndModel M k).Ci _ (endFrame M k _ (endJ M k v))) =
    Complex.I • selectedBodyGauge M _ ((selectedEndModel M k).Ci _ (endFrame M k _ v))
  rw [hgJ, ← ((selectedEndModel M k).C_inv _ hq (endFrame M k (endStar M k) v)).2, endP_conj M k hq,
    selectedBodyGauge_complex M hs]
  rw [((selectedEndModel M k).C_inv _ hq _).1]

/-- **The end gauge** `G_E q = Â_k ∘ g(q)⁻¹ ∘ C q`. -/
@[expose] def endGauge (q : Point) : Fibre →L[ℝ] (Fin (Fintype.card Dt) → ℂ) :=
  endHat M k ∘L Ring.inverse (endFrame M k q) ∘L (selectedEndModel M k).C q

/-- **The end gauge intertwines the replaced structure** `Ci (g J g⁻¹) C` with `I`. -/
theorem endGauge_complex {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) (v : Fibre) :
    endGauge M k q ((selectedEndModel M k).Ci q (endPrincipal M k q ((selectedEndModel M k).C q v)))
      = Complex.I • endGauge M k q v := by
  have hd := endDeep_of_collar M k hq hl
  have hu := endFrame_isUnit M k hq hl
  have hinv : Ring.inverse (endFrame M k q) * endFrame M k q = 1 := Ring.inverse_mul_cancel _ hu
  change endHat M k (Ring.inverse (endFrame M k q) ((selectedEndModel M k).C q
    ((selectedEndModel M k).Ci q (endPrincipal M k q ((selectedEndModel M k).C q v))))) =
      Complex.I • endHat M k (Ring.inverse (endFrame M k q) ((selectedEndModel M k).C q v))
  rw [((selectedEndModel M k).C_inv q hd _).2, endPrincipal_eq]
  change endHat M k ((Ring.inverse (endFrame M k q) * endFrame M k q)
    (endJ M k (Ring.inverse (endFrame M k q) ((selectedEndModel M k).C q v)))) = _
  rw [hinv]
  exact endHat_complex M k _

/-! ### The transition and the patched end gauge -/

/-- The transition `h_k q = G_E q ∘ G_P (e q)⁻¹`. -/
@[expose] def endTransition (q : Point) :
    (Fin (Fintype.card Dt) → ℂ) →L[ℝ] (Fin (Fintype.card Dt) → ℂ) :=
  endGauge M k q ∘L selectedBodyGaugeInv M (((Kd).endChart k).toFun q)

/-- **The transition is complex-linear** on the overlap `{a_k − 1 < dep ≤ a_k}`. -/
theorem endTransition_complex {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q)
    (ha : signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k)
    (y : Fin (Fintype.card Dt) → ℂ) :
    endTransition M k q (Complex.I • y) = Complex.I • endTransition M k q y := by
  have hd := endDeep_of_collar M k hq hl
  have hs : ((Kd).endChart k).toFun q ∈ d₀.val.surface :=
    endChart_mem_surface k (endHalfStrip_of_deep M k hd.2 hd.1)
  change endGauge M k q (selectedBodyGaugeInv M _ (Complex.I • y)) =
    Complex.I • endGauge M k q (selectedBodyGaugeInv M _ y)
  rw [selectedBodyGaugeInv_complex M hs, ← endP_conj M k hd, ← endPrincipal_of_le M k hq hl ha]
  exact endGauge_complex M k hq hl _

/-- **The transition is the identity at the base point.** -/
theorem endTransition_endStar : endTransition M k (endStar M k) = 1 := by
  have hq := endStar_deep M k
  have hs : ((Kd).endChart k).toFun (endStar M k) ∈ d₀.val.surface :=
    endChart_mem_surface k (endHalfStrip_of_deep M k hq.2 hq.1)
  have hu := endFrame_isUnit M k hq.2 (endStar_collar M k)
  have hmul : ∀ x, endFrame M k (endStar M k) (Ring.inverse (endFrame M k (endStar M k)) x) = x :=
    fun x ↦ by simpa using congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T x) (Ring.mul_inverse_cancel _ hu)
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [endTransition, endGauge, endHat, ContinuousLinearMap.comp_apply, hmul,
    ((selectedEndModel M k).C_inv _ hq _).1, selectedBodyGauge_inv M hs,
    one_apply_eq_self]

/-- The retraction profile `λ`: `0` below `a_k − 3/4`, `1` above `a_k − 1/4`. -/
@[expose] def endLambda (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * (s - (selectedDeepDepth M k - 3 / 4)))

/-- The freeze–retract point `q* + λ(dep q)(q − q*)`. -/
@[expose] def endRetract (q : Point) : Point :=
  endStar M k + endLambda M k (signedStripTailLength (decide (k = 0)) q) • (q - endStar M k)

/-- **The patched end gauge**: `h_k(retract q) ∘ G_P (e q)` up to depth `a_k − 1/4`, `G_E` beyond. -/
@[expose] def endPatched (q : Point) : Fibre →L[ℝ] (Fin (Fintype.card Dt) → ℂ) :=
  if signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k - 1 / 4 then
    endTransition M k (endRetract M k q) ∘L selectedBodyGauge M (((Kd).endChart k).toFun q)
  else endGauge M k q


/-! ### Smoothness of the end gauge and of the transition -/

/-- The collar of end `k` beyond depth `c`, in the closed strip. -/
@[expose] def endCollar (c : ℝ) : Set Point :=
  {q | q ∈ Floer.closedStrip ∧ c < signedStripTailLength (decide (k = 0)) q}

theorem endCollar_subset_endDeep :
    endCollar k (selectedDeepDepth M k - 1) ⊆ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
  fun _ hq ↦ endDeep_of_collar M k hq.1 hq.2

theorem endChart_mem_surface_of_deep {q : Point}
    (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start) :
    ((Kd).endChart k).toFun q ∈ d₀.val.surface :=
  endChart_mem_surface k (endHalfStrip_of_deep M k hq.2 hq.1)

theorem contDiffOn_endFrame :
    ContDiffOn ℝ ∞ (endFrame M k) (endDeep (decide (k = 0)) (selectedEndModel M k).start) := by
  have hβ : ContDiff ℝ ∞ (endBeta M k) := contDiff_stripTailModelCutoff _ _
  change ContDiffOn ℝ ∞ (fun q ↦ (1 - endBeta M k q) • endP M k q + (1 + endBeta M k q) • endJ M k) _
  exact ((contDiffOn_const.sub hβ.contDiffOn).smul (contDiffOn_endP M k)).add
    ((contDiffOn_const.add hβ.contDiffOn).smul contDiffOn_const)

theorem contDiffOn_endFrameInv :
    ContDiffOn ℝ ∞ (fun q ↦ Ring.inverse (endFrame M k q)) (endCollar k (selectedDeepDepth M k - 1)) := by
  intro q hq
  have hu := endFrame_isUnit M k hq.1 hq.2
  have h : ContDiffAt ℝ ∞ Ring.inverse ((hu.unit : (Fibre →L[ℝ] Fibre)ˣ) : Fibre →L[ℝ] Fibre) :=
    contDiffAt_ringInverse ℝ _
  rw [IsUnit.unit_spec] at h
  exact h.comp_contDiffWithinAt q
    ((contDiffOn_endFrame M k).mono (endCollar_subset_endDeep M k) q hq)

theorem contDiffOn_endGauge :
    ContDiffOn ℝ ∞ (endGauge M k) (endCollar k (selectedDeepDepth M k - 1)) :=
  contDiffOn_const.clm_comp ((contDiffOn_endFrameInv M k).clm_comp
    ((selectedEndModel M k).C_smooth.mono (endCollar_subset_endDeep M k)))

theorem contDiffOn_bodyGauge_endChart :
    ContDiffOn ℝ ∞ (fun q ↦ selectedBodyGauge M (((Kd).endChart k).toFun q))
      (endDeep (decide (k = 0)) (selectedEndModel M k).start) :=
  (contDiffOn_selectedBodyGauge M).comp (((Kd).endChart k).smooth.mono
    fun _ hq ↦ endHalfStrip_of_deep M k hq.2 hq.1) fun _ hq ↦ endChart_mem_surface_of_deep M k hq

theorem contDiffOn_bodyGaugeInv_endChart :
    ContDiffOn ℝ ∞ (fun q ↦ selectedBodyGaugeInv M (((Kd).endChart k).toFun q))
      (endDeep (decide (k = 0)) (selectedEndModel M k).start) :=
  (contDiffOn_selectedBodyGaugeInv M).comp (((Kd).endChart k).smooth.mono
    fun _ hq ↦ endHalfStrip_of_deep M k hq.2 hq.1) fun _ hq ↦ endChart_mem_surface_of_deep M k hq

theorem contDiffOn_endTransition :
    ContDiffOn ℝ ∞ (endTransition M k) (endCollar k (selectedDeepDepth M k - 1)) :=
  (contDiffOn_endGauge M k).clm_comp
    ((contDiffOn_bodyGaugeInv_endChart M k).mono (endCollar_subset_endDeep M k))

/-! ### The freeze–retract patch -/

theorem signedStripTailLength_add_smul (b : Bool) (p v : Point) (c : ℝ) :
    signedStripTailLength b (p + c • v) = signedStripTailLength b p + c * signedStripTailLength b v := by
  cases b <;> simp [signedStripTailLength]; ring

theorem endLambda_mem (s : ℝ) : 0 ≤ endLambda M k s ∧ endLambda M k s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem endLambda_eq_zero {s : ℝ} (hs : s ≤ selectedDeepDepth M k - 3 / 4) : endLambda M k s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem endLambda_eq_one {s : ℝ} (hs : selectedDeepDepth M k - 1 / 4 ≤ s) : endLambda M k s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem signedStripTailLength_sub (b : Bool) (p v : Point) :
    signedStripTailLength b (p - v) = signedStripTailLength b p - signedStripTailLength b v := by
  cases b <;> simp [signedStripTailLength]; ring

theorem endRetract_depth (q : Point) :
    signedStripTailLength (decide (k = 0)) (endRetract M k q) =
      selectedDeepDepth M k - 1 / 2 + endLambda M k (signedStripTailLength (decide (k = 0)) q) *
        (signedStripTailLength (decide (k = 0)) q - (selectedDeepDepth M k - 1 / 2)) := by
  rw [endRetract, signedStripTailLength_add_smul, signedStripTailLength_sub, endStar_depth]

theorem endRetract_snd (q : Point) :
    (endRetract M k q).2 =
      1 / 2 + endLambda M k (signedStripTailLength (decide (k = 0)) q) * (q.2 - 1 / 2) := by
  simp only [endRetract, endStar, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]

/-- The retraction stays in the overlap `{a_k − 1 < dep < a_k}` of the closed strip. -/
theorem endRetract_mem {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q)
    (ha : signedStripTailLength (decide (k = 0)) q < selectedDeepDepth M k) :
    endRetract M k q ∈ Floer.closedStrip ∧
      selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) (endRetract M k q) ∧
      signedStripTailLength (decide (k = 0)) (endRetract M k q) < selectedDeepDepth M k := by
  obtain ⟨h0, h1⟩ := endLambda_mem M k (signedStripTailLength (decide (k = 0)) q)
  have h1' := sub_nonneg.2 h1
  obtain ⟨hq0, hq1⟩ := hq
  have hq1' := sub_nonneg.2 hq1
  refine ⟨?_, ?_, ?_⟩
  · change (endRetract M k q).2 ∈ Icc (0 : ℝ) 1
    rw [endRetract_snd]
    constructor
    · nlinarith [mul_nonneg h0 hq0]
    · nlinarith [mul_nonneg h0 hq1']
  · rw [endRetract_depth]
    rcases le_or_gt (selectedDeepDepth M k - 1 / 2) (signedStripTailLength (decide (k = 0)) q)
      with h | h
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg h1' (sub_nonneg.2 h.le)]
  · rw [endRetract_depth]
    rcases le_or_gt (selectedDeepDepth M k - 1 / 2) (signedStripTailLength (decide (k = 0)) q)
      with h | h
    · nlinarith [mul_nonneg h1' (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h.le)]

/-- Below `a_k − 3/4` the patched gauge is the body gauge. -/
theorem endPatched_eq_body {q : Point}
    (hs : signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k - 3 / 4) :
    endPatched M k q = selectedBodyGauge M (((Kd).endChart k).toFun q) := by
  have hlam := endLambda_eq_zero M k hs
  rw [endPatched, ite_eq_left (by linarith), endRetract, hlam, zero_smul, add_zero, endTransition_endStar]
  rfl

/-- Beyond `a_k − 1/4` the patched gauge is the end gauge. -/
theorem endPatched_eq_end {q : Point}
    (hs : selectedDeepDepth M k - 1 / 4 < signedStripTailLength (decide (k = 0)) q) :
    endPatched M k q = endGauge M k q := by
  rw [endPatched, ite_eq_right (not_le.2 hs)]

/-- On the overlap the patched gauge is the patched formula. -/
theorem endPatched_eq_formula {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    endPatched M k q =
      endTransition M k (endRetract M k q) ∘L selectedBodyGauge M (((Kd).endChart k).toFun q) := by
  by_cases hs : signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k - 1 / 4
  · rw [endPatched, ite_eq_left hs]
  · have hlam := endLambda_eq_one M k (le_of_lt (not_le.1 hs))
    have hr : endRetract M k q = q := by
      rw [endRetract, hlam, one_smul, add_sub_cancel]
    have hd := endDeep_of_collar M k hq hl
    have hsurf := endChart_mem_surface_of_deep M k hd
    rw [endPatched_eq_end M k (not_le.1 hs), hr]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change endGauge M k q v = endGauge M k q (selectedBodyGaugeInv M _ (selectedBodyGauge M _ v))
    rw [selectedBodyGaugeInv_apply M hsurf]

/-- **The patched gauge intertwines the replaced structure with `I`** on the collar. -/
theorem endPatched_complex {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) (v : Fibre) :
    endPatched M k q ((selectedEndModel M k).Ci q (endPrincipal M k q ((selectedEndModel M k).C q v)))
      = Complex.I • endPatched M k q v := by
  by_cases hs : selectedDeepDepth M k - 1 / 4 < signedStripTailLength (decide (k = 0)) q
  · rw [endPatched_eq_end M k hs]
    exact endGauge_complex M k hq hl v
  · have ha : signedStripTailLength (decide (k = 0)) q < selectedDeepDepth M k := by
      linarith [not_lt.1 hs]
    have hd := endDeep_of_collar M k hq hl
    have hsurf := endChart_mem_surface_of_deep M k hd
    obtain ⟨hr, hrl, hra⟩ := endRetract_mem M k hq hl ha
    rw [endPatched_eq_formula M k hq hl, endPrincipal_of_le M k hq hl ha.le, endP_conj M k hd]
    change endTransition M k _ (selectedBodyGauge M _ (selectedBodyJ M _ v)) =
      Complex.I • endTransition M k _ (selectedBodyGauge M _ v)
    rw [selectedBodyGauge_complex M hsurf, endTransition_complex M k hr hrl hra.le]

/-- **The patched gauge is smooth on the collar.** -/
theorem contDiffOn_endPatched :
    ContDiffOn ℝ ∞ (endPatched M k) (endCollar k (selectedDeepDepth M k - 1)) := by
  set S := endCollar k (selectedDeepDepth M k - 1)
  have hF : ContDiffOn ℝ ∞ (fun q ↦ endTransition M k (endRetract M k q) ∘L
      selectedBodyGauge M (((Kd).endChart k).toFun q))
      (S ∩ {q | signedStripTailLength (decide (k = 0)) q < selectedDeepDepth M k}) := by
    have hR : ContDiff ℝ ∞ (endRetract M k) := by
      have hlam : ContDiff ℝ ∞ fun q : Point ↦ endLambda M k (signedStripTailLength (decide (k = 0)) q) :=
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
          ((contDiff_signedStripTailLength _).sub contDiff_const))))
      exact contDiff_const.add (hlam.smul (contDiff_id.sub contDiff_const))
    refine ((contDiffOn_endTransition M k).comp hR.contDiffOn fun q hq ↦ ?_).clm_comp
      ((contDiffOn_bodyGauge_endChart M k).mono fun q hq ↦ endCollar_subset_endDeep M k hq.1)
    obtain ⟨hr, hrl, -⟩ := endRetract_mem M k hq.1.1 hq.1.2 hq.2
    exact ⟨hr, hrl⟩
  intro q hq
  by_cases hs : selectedDeepDepth M k - 1 / 4 < signedStripTailLength (decide (k = 0)) q
  · have hU : {p : Point | selectedDeepDepth M k - 1 / 4 < signedStripTailLength (decide (k = 0)) p}
        ∈ 𝓝 q := (isOpen_depth_gt k _).mem_nhds hs
    have h := (contDiffOn_endGauge M k) q hq
    refine (h.congr_of_eventuallyEq ?_ (endPatched_eq_end M k hs))
    filter_upwards [nhdsWithin_le_nhds hU] with p hp
    exact endPatched_eq_end M k hp
  · have ha : signedStripTailLength (decide (k = 0)) q < selectedDeepDepth M k := by
      linarith [not_lt.1 hs]
    have hU : {p : Point | signedStripTailLength (decide (k = 0)) p < selectedDeepDepth M k} ∈ 𝓝 q :=
      (isOpen_lt (contDiff_signedStripTailLength _).continuous continuous_const).mem_nhds ha
    have h := (hF q ⟨hq, ha⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S hU)
    refine h.congr_of_eventuallyEq ?_ (endPatched_eq_formula M k hq.1 hq.2)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact endPatched_eq_formula M k hp.1 hp.2

/-! ### The deep end and the cap gauge -/

/-- **The cap gauge of end `k`**: `Â_k ∘ (2 J_k)⁻¹`. -/
@[expose] def excisionCapGauge : Fibre →L[ℝ] (Fin (Fintype.card Dt) → ℂ) :=
  endHat M k ∘L Ring.inverse ((2 : ℝ) • endJ M k)

theorem endJ_endJ (v : Fibre) : endJ M k (endJ M k v) = -v := by
  simpa using congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) (endJ_mul_self M k)

theorem inverse_two_smul_endJ : Ring.inverse ((2 : ℝ) • endJ M k) = -((1 / 2 : ℝ) • endJ M k) := by
  let u : (Fibre →L[ℝ] Fibre)ˣ :=
    { val := (2 : ℝ) • endJ M k
      inv := -((1 / 2 : ℝ) • endJ M k)
      val_inv := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        norm_num [endJ_endJ, smul_smul]
      inv_val := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        norm_num [endJ_endJ, smul_smul] }
  exact Ring.inverse_unit u

/-- **The cap gauge is complex-linear** for `J_k`. -/
theorem excisionCapGauge_complex (v : Fibre) :
    excisionCapGauge M k (endJ M k v) = Complex.I • excisionCapGauge M k v := by
  have hJJ : endJ M k (endJ M k v) = -v := by
    simpa using congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) (endJ_mul_self M k)
  change endHat M k (Ring.inverse ((2 : ℝ) • endJ M k) (endJ M k v)) =
    Complex.I • endHat M k (Ring.inverse ((2 : ℝ) • endJ M k) v)
  rw [inverse_two_smul_endJ, ← endHat_complex]
  simp only [neg_apply, smul_apply, map_neg, map_smul, hJJ]

/-- **Beyond `a_k + 1` the end gauge is the cap gauge read in the source frame `C`.** -/
theorem endGauge_of_ge {q : Point}
    (ha : selectedDeepDepth M k + 1 ≤ signedStripTailLength (decide (k = 0)) q) :
    endGauge M k q = excisionCapGauge M k ∘L (selectedEndModel M k).C q := by
  rw [endGauge, endFrame_of_ge M k ha, excisionCapGauge, ContinuousLinearMap.comp_assoc]



/-- The replaced complex structure of end `k` read in the polygon fibre: `C⁻¹ P' C`. -/
@[expose] def endStructure (q : Point) : Fibre →L[ℝ] Fibre :=
  (selectedEndModel M k).Ci q ∘L endPrincipal M k q ∘L (selectedEndModel M k).C q

theorem endPatched_endStructure {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) (v : Fibre) :
    endPatched M k q (endStructure M k q v) = Complex.I • endPatched M k q v :=
  endPatched_complex M k hq hl v

/-- Up to depth `a_k` the replaced structure is the body structure. -/
theorem endStructure_of_le {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q)
    (ha : signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k) :
    endStructure M k q = selectedBodyJ M (((Kd).endChart k).toFun q) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (selectedEndModel M k).Ci q (endPrincipal M k q ((selectedEndModel M k).C q v)) = _
  rw [endPrincipal_of_le M k hq hl ha, endP_conj M k (endDeep_of_collar M k hq hl)]


end JainFirst.Unconditional.Polygon.Caps.Excision
