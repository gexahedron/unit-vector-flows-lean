module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreOnSlice

/-! The certified old reader at the marked point and the original intrinsic
evaluation derivative give the same completed value. The comparison with
the old zero frame is made on the full real traced disc completion before
restriction to the actual normalization kernel. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.DiscRightInverse

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
set_option quotPrecheck false in
local notation "markOne" => (⟨1,by simp [Floer.closedDisc]⟩ : Floer.closedDisc)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {brane : BraneData I M} {J : SmoothAlmostComplexStructure I M}
  {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} {b : MaslovTwoEvaluationFiber J μL p₀}

variable (d : DiscFaceChart (L := L) (μL := μL) (p₀ := p₀) brane J b 4)

local notation "Vdisc" => RealCompactDiscW1p (p := 4) d.planes

/-- The actual old tube point derivative on the full old W¹⁴ disc source.
Only the represented core is used to identify the native zero frame; the
result acts on every old completed state, not just smooth representatives. -/
theorem ordinaryMarkedDiscArmReader_completed_mark_stateLine
    (R : Vdisc →L[ℝ] C(Floer.closedDisc,E))
    (hR : ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) R)
    (v : Vdisc) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ d.marked.map (t • v) 1) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.marked.frame 0 1).symm (R v markOne))) := by
  let w : Floer.closedDisc := markOne
  obtain ⟨value,tube,r,hr,hV,_,hTube,hMap,_⟩ := d.marked.tube
  have hDense : DenseRange (ordinaryDiscArmSmoothGenerators d.planes).subtype :=
    ordinaryDiscArmSmoothGenerators_denseRange d.planes
  have hRcont : Continuous (fun x : Vdisc ↦ R x w) :=
    (continuous_eval_const w).comp R.continuous
  have hVal : (fun x : Vdisc ↦ value x w) = fun x ↦ R x w :=
    hDense.equalizer ((continuous_eval_const w).comp value.continuous) hRcont (by
      funext x
      obtain ⟨ξ,hξ,_,_,hj⟩ := x.property
      change value x.val w = R x.val w
      exact (hV ξ x.val hξ hj w).trans (hR ξ x.val hξ hj w).symm)
  have h0 : (0 : Vdisc) ∈ d.marked.U := d.marked.core_subset d.marked.zero_core
  let emb (u : E) : (Fin 0 → ℝ) × ℂ × E := (0,1,u)
  let τ : E → M := tube ∘ emb
  have hEmb : ContDiffOn ℝ ∞ emb (ball (0 : E) r) :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id)
  have hτ : ContMDiffOn 𝓘(ℝ, E) I ∞ τ (ball 0 r) :=
    hTube.comp hEmb.contMDiffOn fun u hu ↦ ⟨⟨0,h0,rfl⟩,w.property,mem_ball_zero_iff.mp hu⟩
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I τ (0 : E)
  have hD : HasMFDerivAt 𝓘(ℝ, E) I τ 0 D :=
    ((hτ.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hLine (x : Vdisc) :
      HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ d.marked.map (t • x) 1) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (D (R x w))) := by
    let y := R x w
    have hu : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • x ∈ d.marked.U := by
      have hc : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
      exact hc.continuousAt.preimage_mem_nhds (d.marked.open_U.mem_nhds (by simpa using h0))
    have heq : (fun t : ℝ ↦ d.marked.map (t • x) 1) =ᶠ[𝓝 0] fun t ↦ τ (t • y) := by
      filter_upwards [hu] with t ht
      have htube := (hMap (t • x) ht w).2
      have hxy : value x w = y := congrFun hVal x
      change d.marked.map (t • x) 1 =
        tube ((0 : Fin 0 → ℝ),(1 : ℂ),value (t • x) w) at htube
      change d.marked.map (t • x) 1 = tube ((0 : Fin 0 → ℝ),(1 : ℂ),t • y)
      simpa only [map_smul,ContinuousMap.smul_apply,hxy] using htube
    have hSmul : HasFDerivAt (fun t : ℝ ↦ t • y) ((1 : ℝ →L[ℝ] ℝ).smulRight y) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const y
    have hAt : HasMFDerivAt 𝓘(ℝ, E) I τ ((fun t : ℝ ↦ t • y) 0) D := by
      change HasMFDerivAt 𝓘(ℝ, E) I τ ((0 : ℝ) • y) D
      rw [zero_smul]
      exact hD
    have hc := hAt.comp (0 : ℝ) (hasMFDerivAt_iff_hasFDerivAt.2 hSmul)
    have hLin : D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight y) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (D y) := by
      apply ContinuousLinearMap.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul]
    exact (hc.congr_mfderiv hLin).congr_of_eventuallyEq heq
  have hFrame : (fun x : Vdisc ↦ D (R x w)) =
      fun x ↦ (d.marked.frame 0 1).symm (R x w) :=
    hDense.equalizer (D.continuous.comp hRcont)
      ((d.marked.frame 0 1).symm.continuous.comp hRcont) (by
      funext x
      obtain ⟨ξ,hξ,_,_,hj⟩ := x.property
      have hActual := d.geometry.state_variation 0 d.marked.zero_core ξ x.val hξ hj 1 w.property
      have hActual' : HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ d.marked.map (t • x.val) 1) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.marked.frame 0 1).symm (ξ 1))) := by
        have hPath : (fun t : ℝ ↦ d.marked.map (0 + t • x.val) 1) =
            (fun t : ℝ ↦ d.marked.map (t • x.val) 1) := by
          funext t
          rw [zero_add]
        rw [← hPath]
        exact hActual
      have hAtOne : (1 : ℝ) • D (R x.val w) =
          (1 : ℝ) • (d.marked.frame 0 1).symm (ξ 1) :=
        DFunLike.congr_fun ((hLine x.val).mfderiv.symm.trans hActual'.mfderiv) (1 : ℝ)
      have hx : R x.val w = ξ 1 := hR ξ x.val hξ hj w
      change D (R x.val w) = (d.marked.frame 0 1).symm (R x.val w)
      rw [hx]
      simpa only [one_smul,hx] using hAtOne)
  exact (hLine v).congr_mfderiv
    (congrArg (fun x : E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight x) (congrFun hFrame v))

/-- The old intrinsic tangent embedded at the actual evaluation centre
and expressed in the old reader's exact mark frame. -/
def ordinaryMarkedDiscArmReader_intrinsicNode : brane.modelSpace →L[ℝ] E :=
  (d.marked.frame 0 1).toContinuousLinearMap.comp
    (mfderiv brane.model I brane.embedding d.evaluation.centre)

/-- Completed nodal readback on the literal old normalization slice.
The ambient hypotheses are the actual brane chart and smooth embedding
(they are already supplied for the ordinary face branes). -/
theorem ordinaryMarkedDiscArmReader_completed_node_eval
    (hM : IsManifold brane.model 1 brane.carrier)
    (hemb : MDifferentiableAt brane.model I brane.embedding d.evaluation.centre)
    (R : Vdisc →L[ℝ] C(Floer.closedDisc,E))
    (hR : ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) R)
    (v : d.source) :
    R v.val markOne = ordinaryMarkedDiscArmReader_intrinsicNode d (d.discEvaluation v) := by
  let y := d.evaluation.centre
  let φ := extChartAt brane.model y
  let c₀ : brane.modelSpace := φ y
  let g : ℝ → brane.modelSpace := fun t ↦ d.evaluation.evaluation (t • v) + c₀
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ d.evaluation.region := by
    have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    have hz : (fun t : ℝ ↦ t • v) 0 ∈ d.evaluation.region := by simpa using d.evaluation.zero_mem
    exact hc.continuousAt.preimage_mem_nhds (d.evaluation.open_region.mem_nhds hz)
  have hlift : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ range brane.model ∧
      d.marked.map (t • v.val) 1 = brane.embedding (φ.symm (g t)) := by
    filter_upwards [hev] with t ht
    obtain ⟨z,hz,hzs,he⟩ := d.evaluation.lift (t • v) ht
    have hg : g t = φ z := by
      change d.evaluation.evaluation (t • v) + c₀ = φ z
      rw [he]
      abel
    have hsymm : φ.symm (g t) = z := by rw [hg]; exact φ.left_inv hzs
    refine ⟨?_,?_⟩
    · rw [hg]
      exact extChartAt_target_subset_range y (φ.map_source hzs)
    · rw [hsymm]
      exact hz.symm
  have hLine := ordinaryMarkedDiscArmReader_completed_mark_stateLine d R hR v.val
  have hg : HasFDerivAt g ((1 : ℝ →L[ℝ] ℝ).smulRight (d.discEvaluation v)) 0 := by
    have hs : HasFDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const v
    have he : HasFDerivAt d.evaluation.evaluation d.discEvaluation ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact d.discEvaluation_hasFDerivAt
    have hh := (he.comp (0 : ℝ) hs).add_const c₀
    have hD : d.discEvaluation.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (d.discEvaluation v) := by
      apply ContinuousLinearMap.ext
      intro t
      simp
    rw [hD] at hh
    exact hh
  have hg0 : g 0 = c₀ := by
    change d.evaluation.evaluation ((0 : ℝ) • v) + c₀ = c₀
    rw [zero_smul,d.evaluation.evaluation_zero,zero_add]
  have hgm : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, brane.modelSpace) g 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (d.discEvaluation v)) := hasMFDerivAt_iff_hasFDerivAt.2 hg
  have hS : g ⁻¹' range brane.model ∈ 𝓝 (0 : ℝ) :=
    hlift.mono fun _ ht ↦ ht.1
  have := hM
  have hsymm : HasMFDerivWithinAt 𝓘(ℝ, brane.modelSpace) brane.model φ.symm
      (range brane.model) (g 0) (mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm
        (range brane.model) c₀) := by
    have hmem : c₀ ∈ φ.target := mem_extChartAt_target y
    have hd := (mdifferentiableWithinAt_extChartAt_symm (I := brane.model) hmem).hasMFDerivWithinAt
    rw [hg0]
    exact hd
  have hComp : HasMFDerivAt 𝓘(ℝ) brane.model (φ.symm ∘ g) 0
      ((mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (d.discEvaluation v))) :=
    (HasMFDerivWithinAt.comp (0 : ℝ) hsymm (hgm.hasMFDerivWithinAt (s := g ⁻¹' range brane.model))
      subset_rfl).hasMFDerivAt hS
  have hy : (φ.symm ∘ g) 0 = y := by
    change φ.symm (g 0) = y
    rw [hg0]
    exact φ.left_inv (mem_extChartAt_source y)
  have hEmb : HasMFDerivAt brane.model I brane.embedding ((φ.symm ∘ g) 0)
      (mfderiv brane.model I brane.embedding y) := by
    rw [hy]
    exact hemb.hasMFDerivAt
  have hLiftDer := hEmb.comp (0 : ℝ) hComp
  have hLine' : HasMFDerivAt 𝓘(ℝ) I (brane.embedding ∘ (φ.symm ∘ g)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.marked.frame 0 1).symm (R v.val markOne))) :=
    hLine.congr_of_eventuallyEq (hlift.mono fun _ ht ↦ ht.2.symm)
  have hEq := hLine'.mfderiv.symm.trans hLiftDer.mfderiv
  have hid : mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀ =
      ContinuousLinearMap.id ℝ _ := mfderivWithin_range_extChartAt_symm
  have hNode : (d.marked.frame 0 1).symm (R v.val markOne) =
      mfderiv brane.model I brane.embedding y (d.discEvaluation v) := by
    have h : (1 : ℝ) • (d.marked.frame 0 1).symm (R v.val markOne) =
        mfderiv brane.model I brane.embedding y
          (mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀
            ((1 : ℝ) • d.discEvaluation v)) := DFunLike.congr_fun hEq (1 : ℝ)
    have hOne : mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀
        ((1 : ℝ) • d.discEvaluation v) = d.discEvaluation v := by
      rw [hid]
      exact one_smul ℝ _
    rw [hOne] at h
    exact (one_smul ℝ _).symm.trans h
  calc
    _ = d.marked.frame 0 1 ((d.marked.frame 0 1).symm (R v.val markOne)) :=
      ((d.marked.frame 0 1).apply_symm_apply _).symm
    _ = _ := congrArg (fun z : E ↦ d.marked.frame 0 1 z) hNode

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArmReader_completed_mark_stateLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArmReader_completed_mark_stateLine

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArmReader_completed_node_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArmReader_completed_node_eval
