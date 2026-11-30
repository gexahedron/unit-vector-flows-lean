module

public import TauCeti.Topology.VectorBundle.Contractible
public import TauCeti.Topology.VectorBundle.Orientation.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.LocallyConstant.Basic

/-! An oriented bundle pulled back along a contractible connected base admits a continuous frame with its given orientation. -/

public noncomputable section

open Bundle Filter Function Module Set
open scoped Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {X B F ι : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [R1Space B] [ParacompactSpace B] [ContractibleSpace B] [PreconnectedSpace B] [Nonempty B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- A single ordered, oriented basis along a continuous path in an oriented
bundle, with its full fibre evaluation continuous. -/
theorem exists_continuous_oriented_bundleFrame (f : C(B, X))
    (o : TauCeti.VectorBundleOrientation F E ι) (hι : Fintype.card ι = finrank ℝ F) :
    ∃ β : ∀ b, Basis ι ℝ (E (f b)),
      (∀ b, (β b).orientation = o (f b)) ∧
      Continuous (fun q : B × (ι → ℝ) ↦ TotalSpace.mk' F (f q.1) ((β q.1).equivFun.symm q.2)) := by
  let Bf := (⇑f) *ᵖ E
  let p := o.pullback f
  let : ∀ b, IsTopologicalAddGroup (Bf b) := fun b ↦ inferInstanceAs (IsTopologicalAddGroup (E (f b)))
  let : ∀ b, ContinuousSMul ℝ (Bf b) := fun b ↦ inferInstanceAs (ContinuousSMul ℝ (E (f b)))
  obtain ⟨e, he, heU⟩ := TauCeti.exists_trivialization_baseSet_eq_univ_of_contractibleSpace ℝ F Bf
  let : e.IsLinear ℝ := he
  have hE (b : B) : b ∈ e.baseSet := heU ▸ mem_univ b
  let r := fun b ↦ e.mapOrientation ι (hE b) (p b)
  have hLoc : IsLocallyConstant r := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun b ↦ ?_
    let t := trivializationAt F Bf b
    have hb : b ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
    let C := fun x ↦ (t.coordChangeL ℝ e x : F →L[ℝ] F)
    have hCc : ContinuousOn C t.baseSet := by
      apply continuousOn_clm_apply.2
      intro v
      have hV : ContinuousOn (fun x ↦ TotalSpace.mk' F (E := Bf) x (t.symm x v)) t.baseSet :=
        t.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦
          ⟨hx, mem_univ v⟩
      have hQ : ContinuousOn (fun x ↦ (e (TotalSpace.mk' F (E := Bf) x (t.symm x v))).2) t.baseSet :=
        (e.continuousOn.comp hV fun x _ ↦ e.mem_source.2 (hE x)).snd
      exact hQ.congr (fun x hx ↦ t.coordChangeL_apply e ⟨hx, hE x⟩ v)
    let d := fun x ↦ (C x).det
    have hdc : ContinuousAt d b := ContinuousLinearMap.continuous_det.continuousAt.comp
      (hCc.continuousAt (t.open_baseSet.mem_nhds hb))
    have hdb : d b ≠ 0 := by
      have h := (LinearEquiv.det (t.coordChangeL ℝ e b).toLinearEquiv).ne_zero
      rwa [LinearEquiv.coe_det] at h
    have hPos : ∀ᶠ x in 𝓝 b, 0 < d x * d b :=
      (hdc.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.2 hdb))
    filter_upwards [p.eventually_mapOrientation_eq hι t hb, t.open_baseSet.mem_nhds hb, hPos]
      with x hx hxt hxpos
    unfold r
    rw [Trivialization.mapOrientation_eq_map_coordChangeL t e hxt (hE x), hx hxt,
      Trivialization.mapOrientation_eq_map_coordChangeL t e hb (hE b),
      Orientation.map_eq_map_iff_det_mul_pos _ _ _ hι]
    exact hxpos
  let b₀ : B := Classical.arbitrary B
  let β₀ := (r b₀).someBasis hι
  let β : ∀ b, Basis ι ℝ (E (f b)) := fun b ↦ β₀.map (e.linearEquivAt ℝ b (hE b)).symm
  refine ⟨β, fun b ↦ ?_, ?_⟩
  · have hRead : e.mapOrientation ι (hE b) (p b) = β₀.orientation :=
      (hLoc.apply_eq_of_preconnectedSpace b b₀).trans (Orientation.someBasis_orientation _ _).symm
    simpa only [β, TauCeti.VectorBundleOrientation.pullback_apply, p] using
      ((e.mapOrientation_eq_orientation_iff (hE b) β₀ (p b)).mp hRead).symm
  · have hEval : Continuous fun q : B × (ι → ℝ) ↦ TotalSpace.mk' F (E := Bf) q.1
        (e.symm q.1 (β₀.equivFun.symm q.2)) :=
      e.continuousOn_symm.comp_continuous
        (continuous_fst.prodMk (β₀.equivFun.symm.continuous_of_finiteDimensional.comp continuous_snd))
        (fun q ↦ ⟨hE q.1, mem_univ _⟩)
    refine ((Pullback.continuous_lift F E f).comp hEval).congr fun q ↦ ?_
    change TotalSpace.mk' F (f q.1) (e.symm q.1 (β₀.equivFun.symm q.2)) = _
    congr 1

end JainFirst.Floer.V4

