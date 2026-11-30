module

public import JainFirst.J0HomogeneousRegularity
import all JainFirst.DiscSobolev
import all JainFirst.DiscGaugedRiemannRoch
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The simple-divisor reflection bound for a disc kernel

If an action matrix has exactly one simple determinant zero, its inverse applied to
a holomorphic section has at most a simple pole. An adjugate value at that zero detects
the residue. When it vanishes, divided differences remove the pole. Real boundary values
then force a constant. Evaluation at one boundary point and the residue therefore detect
the whole Sobolev kernel. This proves the bound needed for Maslov-two regularity without
assuming a holomorphic splitting.

The matrix realization and its relation to the tangent boundary loop are explicit inputs.
This module does not construct such a realization along every triangle disc.
-/

public noncomputable section

open Complex Filter Function Matrix MeasureTheory Metric Module Set TauCeti
open scoped ComplexConjugate ENNReal NNReal Topology

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

private theorem _root_.DiffContOnCl.mul {f g : ℂ → ℂ} {s : Set ℂ}
    (hf : DiffContOnCl ℂ f s) (hg : DiffContOnCl ℂ g s) :
    DiffContOnCl ℂ (fun z ↦ f z * g z) s :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

/-- A holomorphic quotient with real boundary values, one possible simple pole, zero
residue and one zero boundary value vanishes identically. The removable value is
constructed by divided differences; no extension across the circle is assumed. -/
theorem eqOn_zero_of_simple_divisor_real_boundary {f d : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 1)) (hd : DiffContOnCl ℂ d (ball 0 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hda : d a = 0) (hda' : deriv d a ≠ 0)
    (hdz : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ a → d z ≠ 0)
    (hfa : f a = 0)
    (hreal : ∀ w : Circle, f w / d w = conj (f w / d w))
    (w : Circle) (hfw : f w = 0) : EqOn f 0 (closedBall 0 1) := by
  have hna : ball (0 : ℂ) 1 ∈ 𝓝 a := isOpen_ball.mem_nhds ha
  have hnac : closedBall (0 : ℂ) 1 ∈ 𝓝 a :=
    mem_of_superset hna ball_subset_closedBall
  have hdc : ContinuousOn d (closedBall 0 1) := by
    simpa only [closure_ball (0 : ℂ) one_ne_zero] using hd.2
  have hfc : ContinuousOn f (closedBall 0 1) := by
    simpa only [closure_ball (0 : ℂ) one_ne_zero] using hf.2
  have hsd : ∀ z ∈ closedBall (0 : ℂ) 1, dslope d a z ≠ 0 := by
    intro z hz
    by_cases hza : z = a
    · simpa only [hza, dslope_same] using hda'
    · rw [dslope_of_ne _ hza, slope, hda]
      simp only [vsub_eq_sub, sub_zero, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 hza)) (hdz z hz hza)
  let q : ℂ → ℂ := fun z ↦ dslope f a z / dslope d a z
  have hq : DiffContOnCl ℂ q (ball 0 1) := by
    refine ⟨((Complex.differentiableOn_dslope hna).2 hf.1).div
      ((Complex.differentiableOn_dslope hna).2 hd.1)
      (fun z hz ↦ hsd z (ball_subset_closedBall hz)), ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact ((continuousOn_dslope hnac).2 ⟨hfc, hf.1.differentiableAt hna⟩).div
      ((continuousOn_dslope hnac).2 ⟨hdc, hd.1.differentiableAt hna⟩) hsd
  have hqe {z : ℂ} (hza : z ≠ a) : q z = f z / d z := by
    dsimp only [q]
    rw [dslope_of_ne _ hza, dslope_of_ne _ hza, slope, slope, hfa, hda]
    simp only [vsub_eq_sub, sub_zero, smul_eq_mul]
    field_simp [sub_ne_zero.2 hza]
  have hwa (v : Circle) : (v : ℂ) ≠ a := by
    intro hv
    have h := mem_ball_zero_iff.1 ha
    rw [← hv, v.norm_coe] at h
    exact lt_irrefl _ h
  have hqr : ∀ v ∈ sphere (0 : ℂ) 1, q v = v ^ (0 : ℤ) * conj (q v) := by
    intro v hv
    simpa only [hqe (hwa ⟨v, hv⟩), zpow_zero, one_mul] using hreal ⟨v, hv⟩
  have hmem : (fun z : closedBall (0 : ℂ) 1 ↦ q z) ∈
      unitDiscCauchyRiemannKernel 0 :=
    mem_unitDiscCauchyRiemannKernel_iff.2 ⟨q, hq, hqr, rfl⟩
  obtain ⟨r, hr⟩ := mem_unitDiscCauchyRiemannKernel_zero_iff.1 hmem
  have hqw : q w = 0 := by rw [hqe (hwa w), hfw, zero_div]
  have hr0 : (r : ℂ) = 0 :=
    (congrFun hr (circleInclusion w)).symm.trans hqw
  intro z hz
  by_cases hza : z = a
  · simpa only [hza, Pi.zero_apply] using hfa
  · have hqz : q z = 0 := (congrFun hr ⟨z, hz⟩).trans hr0
    rw [hqe hza, div_eq_zero_iff] at hqz
    exact hqz.resolve_right (hdz z hz hza)

private theorem diffContOnCl_det {S : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hS : ∀ i j, DiffContOnCl ℂ (fun z ↦ S z i j) (ball 0 1)) :
    DiffContOnCl ℂ (fun z ↦ (S z).det) (ball 0 1) := by
  simp only [Matrix.det_fin_three]
  exact (((((hS 0 0).mul (hS 1 1)).mul (hS 2 2)).sub
    (((hS 0 0).mul (hS 1 2)).mul (hS 2 1))).sub
      (((hS 0 1).mul (hS 1 0)).mul (hS 2 2))).add
        (((hS 0 1).mul (hS 1 2)).mul (hS 2 0)) |>.add
          (((hS 0 2).mul (hS 1 0)).mul (hS 2 1)) |>.sub
            (((hS 0 2).mul (hS 1 1)).mul (hS 2 0))

private theorem diffContOnCl_adjugate {S : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hS : ∀ i j, DiffContOnCl ℂ (fun z ↦ S z i j) (ball 0 1)) (i j : Fin 3) :
    DiffContOnCl ℂ (fun z ↦ (S z).adjugate i j) (ball 0 1) := by
  simp only [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    first
    | exact ((hS _ _).mul (hS _ _)).sub ((hS _ _).mul (hS _ _))
    | exact ((hS _ _).mul (hS _ _)).neg.add ((hS _ _).mul (hS _ _))

/-- For a holomorphic action matrix with one simple determinant zero, the residue
and a single boundary evaluation detect every holomorphic section whose boundary
lies in the real image of the matrix. -/
theorem eqOn_zero_of_adjugate_and_boundary {S : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hS : ∀ i j, DiffContOnCl ℂ (fun z ↦ S z i j) (ball 0 1))
    {g : ℂ → Fin 3 → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hda : (S a).det = 0)
    (hda' : deriv (fun z ↦ (S z).det) a ≠ 0)
    (hdz : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ a → (S z).det ≠ 0)
    (hboundary : ∀ v : Circle, ∃ c : Fin 3 → ℝ,
      (S v) *ᵥ (fun j ↦ (c j : ℂ)) = g v)
    (hres : (S a).adjugate *ᵥ g a = 0) (w : Circle) (hgw : g w = 0) :
    EqOn g 0 (closedBall 0 1) := by
  have hgc (i : Fin 3) : DiffContOnCl ℂ (fun z ↦ g z i) (ball 0 1) :=
    ⟨differentiableOn_pi.1 hg.1 i, continuousOn_pi.1 hg.2 i⟩
  have hf (i : Fin 3) : DiffContOnCl ℂ
      (fun z ↦ ((S z).adjugate *ᵥ g z) i) (ball 0 1) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((diffContOnCl_adjugate hS i 0).mul (hgc 0)).add
      ((diffContOnCl_adjugate hS i 1).mul (hgc 1))).add
        ((diffContOnCl_adjugate hS i 2).mul (hgc 2))
  have hfzero (i : Fin 3) :
      EqOn (fun z ↦ ((S z).adjugate *ᵥ g z) i) 0 (closedBall 0 1) := by
    apply eqOn_zero_of_simple_divisor_real_boundary (hf i) (diffContOnCl_det hS)
      ha hda hda' hdz (congrFun hres i) _ w (by simp [hgw])
    intro v
    obtain ⟨c, hc⟩ := hboundary v
    have hv : (S v).det ≠ 0 := hdz v (sphere_subset_closedBall v.property) (by
      intro hv
      have h := mem_ball_zero_iff.1 ha
      rw [← hv, v.norm_coe] at h
      exact lt_irrefl _ h)
    rw [← hc, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hv,
      conj_ofReal]
  have hgz : EqOn g 0 (ball 0 1 \ {a}) := by
    intro z hz
    have hv : (S z).adjugate *ᵥ g z = 0 := by
      ext i
      exact hfzero i (ball_subset_closedBall hz.1)
    have h := congrArg (fun v ↦ (S z) *ᵥ v) hv
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact (smul_eq_zero.1 h).resolve_left
      (hdz z (ball_subset_closedBall hz.1) hz.2)
  have hcont : ContinuousOn g (closedBall 0 1) := by
    simpa only [closure_ball (0 : ℂ) one_ne_zero] using hg.2
  have hae : g =ᶠ[𝓝[≠] a] fun _ ↦ 0 := by
    change ∀ᶠ z in 𝓝[≠] a, g z = 0
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ball.mem_nhds ha] with z hz hza
    exact hgz ⟨hz, hza⟩
  have hga : g a = 0 := tendsto_nhds_unique
    (((hg.1.differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hae.symm)
  have hgb : EqOn g 0 (ball 0 1) := by
    intro z hz
    by_cases hza : z = a
    · simpa only [hza, Pi.zero_apply] using hga
    · exact hgz ⟨hz, hza⟩
  exact hgb.of_subset_closure hcont continuousOn_const ball_subset_closedBall
    (by rw [closure_ball (0 : ℂ) one_ne_zero])

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

set_option maxHeartbeats 4000000 in
/-- The real dimension of the weak disc kernel is at most the boundary dimension
plus twice the complex dimension of the action-matrix kernel at its simple zero.
In rank three with a residue line this is the required bound of five. -/
theorem finrank_ker_boundaryDbarL_le_of_simple_action_divisor (hp : 2 < p)
    (Λ : Circle → Submodule ℝ (Fin 3 → ℂ))
    (S : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀ i j, DiffContOnCl ℂ (fun z ↦ S z i j) (ball 0 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hda : (S a).det = 0)
    (hda' : deriv (fun z ↦ (S z).det) a ≠ 0)
    (hdz : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ a → (S z).det ≠ 0)
    (hspan : ∀ (v : Circle) x, x ∈ Λ v →
      ∃ c : Fin 3 → ℝ, (S v) *ᵥ (fun j ↦ (c j : ℂ)) = x)
    (w : Circle) :
    finrank ℝ (boundaryDbarL hp id Λ).ker ≤
      finrank ℝ (Λ w) + 2 * finrank ℂ (S a).mulVecLin.ker := by
  let K := (boundaryDbarL hp id Λ).ker
  let ev (z : closedBall (0 : ℂ) 1) : K →ₗ[ℝ] (Fin 3 → ℂ) :=
    ((ContinuousMap.evalCLM ℝ z).comp (representativeL hp)).toLinearMap.comp
      ((boundarySubmodule hp id Λ).subtype.comp K.subtype)
  let b : K →ₗ[ℝ] Λ w := (ev (circleInclusion w)).codRestrict _ (fun u ↦
    (mem_boundarySubmodule hp id Λ).1 u.val.property w)
  let R : K →ₗ[ℝ] (Fin 3 → ℂ) :=
    ((S a).adjugate.mulVecLin.restrictScalars ℝ).comp
      (ev ⟨a, ball_subset_closedBall ha⟩)
  have hR (u : K) : R u ∈ (S a).mulVecLin.ker := by
    change (S a) *ᵥ ((S a).adjugate *ᵥ
      representativeL hp u.val.val ⟨a, ball_subset_closedBall ha⟩) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hda, zero_smul, Matrix.zero_mulVec]
  let r : K →ₗ[ℝ] (S a).mulVecLin.ker :=
    { toFun := fun u ↦ ⟨R u, hR u⟩
      map_add' := fun u v ↦ Subtype.ext (R.map_add u v)
      map_smul' := fun c u ↦ Subtype.ext (R.map_smul c u) }
  let T : K →ₗ[ℝ] (Λ w) × (S a).mulVecLin.ker := b.prod r
  have hzero (u : K) (hu : T u = 0) : u = 0 := by
    obtain ⟨g, hgc, hga, hgr⟩ :=
      exists_continuousOn_representative (E := Fin 3 → ℂ) (q := p) hp u.val.val
    have hdbar : dbarL u.val.val = 0 := u.property
    have hw := (hasWeakConjWirtingerDerivOn u.val.val).congr_ae hga
    have hw0 : HasWeakConjWirtingerDerivOn volume disc g 0 :=
      hw.congr_ae_deriv (by rw [hdbar]; exact Lp.coeFn_zero _ _ _)
    have hg : DiffContOnCl ℂ g (ball 0 1) :=
      ⟨hw0.differentiableOn (hgc.mono ball_subset_closedBall),
        by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
    have hres : (S a).adjugate *ᵥ g a = 0 := by
      have h := congrArg (fun y : (Λ w) × (S a).mulVecLin.ker ↦ y.2.val) hu
      change (S a).adjugate *ᵥ
        representativeL hp u.val.val ⟨a, ball_subset_closedBall ha⟩ = 0 at h
      rwa [hgr] at h
    have hgw : g w = 0 := by
      have h := congrArg (fun y : (Λ w) × (S a).mulVecLin.ker ↦ y.1.val) hu
      change representativeL hp u.val.val (circleInclusion w) = 0 at h
      rwa [hgr] at h
    have hgz := eqOn_zero_of_adjugate_and_boundary hS hg ha hda hda' hdz
      (fun v ↦ by
        apply hspan v
        have hc := (mem_boundarySubmodule hp id Λ).1 u.val.property v
        rw [hgr] at hc
        exact hc) hres w hgw
    have hv : valueL u.val.val = 0 := by
      apply Lp.ext
      filter_upwards [hga, ae_restrict_mem disc.isOpen.measurableSet,
        Lp.coeFn_zero (Fin 3 → ℂ) (p : ℝ≥0∞) discMeasure] with z hz hzD hz0
      rw [hz, hz0, hgz (ball_subset_closedBall hzD)]
    apply Subtype.ext
    apply Subtype.ext
    exact valueL_injective (hv.trans (map_zero valueL).symm)
  have hinj : Injective T := by
    intro u v huv
    exact sub_eq_zero.1 (hzero (u - v)
      ((T.map_sub u v).trans (sub_eq_zero.2 huv)))
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [finrank_prod, finrank_real_of_complex] using hdim

/-- A rank-three Maslov-two boundary problem is regular when its real boundary
is generated by a holomorphic action matrix with one simple determinant zero and
at most a complex line of isotropy there. A holomorphic splitting is unnecessary. -/
theorem maslovTwo_boundaryDbarL_regular_of_simple_action_divisor (hp : 2 < p)
    (Λ : TotallyRealLoop (Fin 3 → ℂ))
    (hΛ : IsC1TotallyRealBoundary (circlePlanes Λ)) (hμ : Λ.maslovIndex = 2)
    (S : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀ i j, DiffContOnCl ℂ (fun z ↦ S z i j) (ball 0 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hda : (S a).det = 0)
    (hda' : deriv (fun z ↦ (S z).det) a ≠ 0)
    (hdz : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ a → (S z).det ≠ 0)
    (hspan : ∀ (v : Circle) x, x ∈ circlePlanes Λ v →
      ∃ c : Fin 3 → ℝ, (S v) *ᵥ (fun j ↦ (c j : ℂ)) = x)
    (hiso : finrank ℂ (S a).mulVecLin.ker ≤ 1) :
    Surjective (boundaryDbarL hp id (circlePlanes Λ)) ∧
      (boundaryDbarL hp id (circlePlanes Λ)).IsFredholm ∧
      (boundaryDbarL hp id (circlePlanes Λ)).index = 5 := by
  apply maslovTwo_boundaryDbarL_regular_of_kernel_bound hp Λ hΛ hμ
  have hdim : finrank ℝ (circlePlanes Λ (1 : Circle)) = 3 := by
    rw [circlePlanes, (Λ.isMaximalTotallyReal _).finrank_eq_finrank_complex]
    simp
  have h := finrank_ker_boundaryDbarL_le_of_simple_action_divisor hp
    (circlePlanes Λ) S hS ha hda hda' hdz hspan 1
  rw [hdim] at h
  omega

end JainFirst.DiscSobolev
