module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactQuadraticBounds
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-! The tame locus of a smooth two-form and smooth complex structure is
open, without any global uniformity requirement on a noncompact ambient. -/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The quadratic form evaluated on the original tangent bundle is continuous. -/
theorem continuous_form_pairing_on_tangentBundle (form : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M) :
    Continuous (fun v : TangentBundle I M ↦ form.eval₂ v.1 v.2 (J v.1 v.2)) := by
  have hid : ContMDiff I.tangent I.tangent ∞ (id : TangentBundle I M → TangentBundle I M) :=
    contMDiff_id
  have hJ := J.contMDiff_apply hid
  exact (SmoothForm.contMDiff_apply form hid hJ).continuous

def graphTameLocus (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Set M :=
  {x | ∀ v : TangentSpace I x, v ≠ 0 → 0 < form.eval₂ x v (J x v)}

theorem graphTameLocus_isOpen (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) :
    IsOpen (graphTameLocus form J) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := trivializationAt E (TangentSpace I) x
  let _ : e.IsLinear ℝ := by dsimp [e]; infer_instance
  let U := e.baseSet
  let f : U × E → ℝ := fun q ↦
    form.eval₂ q.1 (e.symm q.1 q.2) (J q.1 (e.symm q.1 q.2))
  have hf : Continuous f := by
    have hv : Continuous (fun q : U × E ↦ ((q.1 : M), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun q : U × E ↦ ((q.1 : M), q.2)) univ (e.baseSet ×ˢ (univ : Set E)) :=
      fun q _ ↦ ⟨q.1.property, mem_univ _⟩
    exact continuousOn_univ.mp ((continuous_form_pairing_on_tangentBundle form J).continuousOn.comp
      (e.continuousOn_symm.comp hv.continuousOn hmaps) (mapsTo_univ _ _))
  let Q : Set U := {q | ∀ v ∈ sphere (0 : E) 1, 0 < f (q,v)}
  have hQo : IsOpen Q := isOpen_forall_unit_positive hf
  let xU : U := ⟨x, mem_baseSet_trivializationAt E (TangentSpace I) x⟩
  have hunit (q : U) {v : E} (hv : v ∈ sphere (0 : E) 1) :
      (e.symm q v : TangentSpace I (q : M)) ≠ 0 := by
    have hvn : v ≠ 0 := by
      intro hz
      subst v
      simp at hv
    intro hz
    apply hvn
    let L := e.continuousLinearEquivAt ℝ (q : M) q.property
    have hL : (L.symm : E → TangentSpace I (q : M)) = e.symmL ℝ (q : M) :=
      e.symm_continuousLinearEquivAt_eq (R := ℝ) q.property
    apply L.symm.injective
    rw [hL, e.symmL_apply q.property, map_zero]
    exact hz
  have hxQ : xU ∈ Q := fun v hv ↦ hx (e.symm x v) (hunit xU hv)
  have hO : IsOpen ((Subtype.val : U → M) '' Q) :=
    e.open_baseSet.isOpenEmbedding_subtypeVal.isOpenMap Q hQo
  refine Filter.mem_of_superset (hO.mem_nhds ⟨xU,hxQ,rfl⟩) ?_
  rintro _ ⟨q,hq,rfl⟩ v hv
  let L := e.continuousLinearEquivAt ℝ (q : M) q.property
  let a := L v
  have ha : a ≠ 0 := fun h ↦ hv (L.injective (h.trans (map_zero L).symm))
  let n := ‖a‖
  have hn : 0 < n := norm_pos_iff.mpr ha
  have hs : n⁻¹ • a ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hn.ne'
  have h := hq (n⁻¹ • a) hs
  change 0 < form.eval₂ q (e.symm q (n⁻¹ • a)) (J q (e.symm q (n⁻¹ • a))) at h
  have he : e.symm q (n⁻¹ • a) = n⁻¹ • v := by
    have hL : (L.symm : E → TangentSpace I (q : M)) = e.symmL ℝ (q : M) :=
      e.symm_continuousLinearEquivAt_eq (R := ℝ) q.property
    calc
      e.symm q (n⁻¹ • a) = e.symmL ℝ (q : M) (n⁻¹ • a) := (e.symmL_apply (R := ℝ) q.property _).symm
      _ = L.symm (n⁻¹ • a) := (congrFun hL _).symm
      _ = n⁻¹ • v := by rw [map_smul, L.symm_apply_apply]
  rw [he, ← SmoothForm.bilinFormAt_apply] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hi : 0 < n⁻¹ := inv_pos.mpr hn
  change 0 < form.eval₂ q v (J q v)
  rw [← SmoothForm.bilinFormAt_apply]
  exact lt_of_not_ge fun h0 ↦
    (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hi.le
      (mul_nonpos_of_nonneg_of_nonpos hi.le h0))) h

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.graphTameLocus_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.graphTameLocus_isOpen
