module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenTameRegion
import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AffineCharts

/-! A compact-base comparison of continuous homogeneous quadratic
quantities on the original tangent bundle. The argument is subordinate to
local trivializations, so it does not assume a global frame. -/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "TB" => TangentBundle I M

/-- Real quadratic homogeneity, without any symmetry or bilinearity
requirement in the packaging. -/
def TangentQuadraticHomogeneous (f : TB → ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x) (a : ℝ),
    f ⟨x, a • v⟩ = a ^ 2 * f ⟨x, v⟩

theorem isOpen_tangent_quadratic_positive {f : TB → ℝ} (hf : Continuous f)
    (hHom : TangentQuadraticHomogeneous f) :
    IsOpen {x : M | ∀ v : TangentSpace I x, v ≠ 0 → 0 < f ⟨x,v⟩} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := trivializationAt E (TangentSpace I) x
  let _ : e.IsLinear ℝ := by dsimp [e]; infer_instance
  let U := e.baseSet
  let f' : U × E → ℝ := fun q ↦ f ⟨q.1,e.symm q.1 q.2⟩
  have hf' : Continuous f' := by
    have hv : Continuous (fun q : U × E ↦ ((q.1 : M), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun q : U × E ↦ ((q.1 : M), q.2)) univ (e.baseSet ×ˢ (univ : Set E)) :=
      fun q _ ↦ ⟨q.1.property, mem_univ _⟩
    exact continuousOn_univ.mp (hf.continuousOn.comp
      (e.continuousOn_symm.comp hv.continuousOn hmaps) (mapsTo_univ _ _))
  let Q : Set U := {q | ∀ v ∈ sphere (0 : E) 1, 0 < f' (q,v)}
  have hQo : IsOpen Q := isOpen_forall_unit_positive hf'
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
  change 0 < f ⟨q, e.symm q (n⁻¹ • a)⟩ at h
  have he : e.symm q (n⁻¹ • a) = n⁻¹ • v := by
    have hL : (L.symm : E → TangentSpace I (q : M)) = e.symmL ℝ (q : M) :=
      e.symm_continuousLinearEquivAt_eq (R := ℝ) q.property
    calc
      e.symm q (n⁻¹ • a) = e.symmL ℝ (q : M) (n⁻¹ • a) := (e.symmL_apply (R := ℝ) q.property _).symm
      _ = L.symm (n⁻¹ • a) := (congrFun hL _).symm
      _ = n⁻¹ • v := by rw [map_smul, L.symm_apply_apply]
  rw [he, hHom] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- At one fibre, a positive quadratic quantity strictly dominates any
continuous quadratic quantity after multiplication by a positive scalar. -/
theorem exists_pointwise_tangent_quadratic_domination {f g : TB → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hF : TangentQuadraticHomogeneous f) (hG : TangentQuadraticHomogeneous g)
    (x : M) (hpos : ∀ v : TangentSpace I x, v ≠ 0 → 0 < f ⟨x,v⟩) :
    ∃ C > 0, ∀ v : TangentSpace I x, v ≠ 0 → g ⟨x,v⟩ < C * f ⟨x,v⟩ := by
  classical
  let e := trivializationAt E (TangentSpace I) x
  let hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let _ : e.IsLinear ℝ := by dsimp [e]; infer_instance
  let L := e.continuousLinearEquivAt ℝ x hx
  let F : E → ℝ := fun a ↦ f ⟨x,L.symm a⟩
  let G : E → ℝ := fun a ↦ g ⟨x,L.symm a⟩
  have hcont : Continuous (fun a : E ↦ (⟨x,L.symm a⟩ : TB)) :=
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x).comp L.symm.continuous
  let S := sphere (0 : E) 1
  have hvn {v : E} (hv : v ∈ S) : v ≠ 0 := by
    intro hz
    subst v
    simp [S] at hv
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS
      (hf.comp hcont).continuousOn
    let m := F a
    have hm0 : 0 < m := hpos _ (fun hz ↦ hvn ha (L.symm.injective (hz.trans (map_zero L.symm).symm)))
    obtain ⟨B,hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
      (hg.comp hcont).continuousOn
    let C := (max 0 B + 1) / m
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    intro v hv
    let n := ‖L v‖
    have hn : 0 < n := norm_pos_iff.mpr (fun hz ↦ hv (L.injective (hz.trans (map_zero L).symm)))
    let b := n⁻¹ • L v
    have hb : b ∈ S := by
      change dist (n⁻¹ • L v) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
      exact inv_mul_cancel₀ hn.ne'
    have hLb : L.symm b = n⁻¹ • v := by
      dsimp [b]
      rw [map_smul, L.symm_apply_apply]
    have hFb : m ≤ (n⁻¹) ^ 2 * f ⟨x,v⟩ := by
      have h := hm hb
      change m ≤ f ⟨x,L.symm b⟩ at h
      rwa [hLb, hF] at h
    have hGb : (n⁻¹) ^ 2 * g ⟨x,v⟩ ≤ B := by
      have h : G b ≤ B := (le_abs_self _).trans (hB b hb)
      change g ⟨x,L.symm b⟩ ≤ B at h
      rwa [hLb, hG] at h
    apply (mul_lt_mul_iff_of_pos_left (show 0 < (n⁻¹) ^ 2 by positivity)).mp
    rw [← mul_assoc, mul_comm ((n⁻¹) ^ 2) C, mul_assoc]
    refine hGb.trans_lt ((show B < C * m by
      dsimp [C]
      rw [div_mul_cancel₀ _ hm0.ne']
      linarith [le_max_right (0 : ℝ) B]).trans_le ?_)
    exact mul_le_mul_of_nonneg_left hFb (by dsimp [C]; positivity)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro v hv
    have hn : 0 < ‖L v‖ := norm_pos_iff.mpr (fun hz ↦ hv (L.injective (hz.trans (map_zero L).symm)))
    exfalso
    apply hS
    refine ⟨‖L v‖⁻¹ • L v, ?_⟩
    change dist (‖L v‖⁻¹ • L v) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hn.ne'

/-- A single positive scalar dominates the continuous quadratic quantity
on all fibres over the retained compact containment. -/
theorem exists_uniform_tangent_quadratic_domination {f g : TB → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hF : TangentQuadraticHomogeneous f) (hG : TangentQuadraticHomogeneous g)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < f ⟨x,v⟩)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ∀ v : TangentSpace I x, g ⟨x,v⟩ ≤ C * f ⟨x,v⟩ := by
  classical
  choose C hC hdom using fun x : M ↦
    exists_pointwise_tangent_quadratic_domination hf hg hF hG x (hpos x)
  let O : M → Set M := fun x ↦ {y | ∀ v : TangentSpace I y, v ≠ 0 → 0 < C x * f ⟨y,v⟩ - g ⟨y,v⟩}
  have hO (x : M) : IsOpen (O x) := by
    apply isOpen_tangent_quadratic_positive ((continuous_const.mul hf).sub hg)
    intro y v a
    change C x * f ⟨y,a • v⟩ - g ⟨y,a • v⟩ = a ^ 2 * (C x * f ⟨y,v⟩ - g ⟨y,v⟩)
    rw [hF y v a, hG y v a]
    ring
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover O hO fun x _ ↦ mem_iUnion.2
    ⟨x, fun v hv ↦ sub_pos.mpr (hdom x v hv)⟩
  obtain ⟨B,hB,hbound⟩ := Extraction.SmallEnergy.exists_nonneg_ge_of_finset T C
  refine ⟨B+1,by linarith,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hzero (h : TB → ℝ) (hh : TangentQuadraticHomogeneous h) :
        h ⟨x,0⟩ = 0 := by simpa using hh x 0 0
    rw [hzero f hF, hzero g hG, mul_zero]
  · obtain ⟨i,hi,hix⟩ := mem_iUnion₂.1 (hT hx)
    have h := sub_pos.mp (hix v hv)
    exact h.le.trans (mul_le_mul_of_nonneg_right ((hbound i hi).trans (by linarith)) (hpos x v hv).le)


end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.isOpen_tangent_quadratic_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.isOpen_tangent_quadratic_positive
