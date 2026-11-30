module

public import JainFirst.DiscSobolevBoundaryChart
public import JainFirst.DiscLinearizationHemisphere
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import all JainFirst.DiscLinearizationHemisphere
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev
import all JainFirst.EquatorDiscRegularity

/-!
# Normalized Sobolev charts for hemisphere discs

The Blaschke normal form supplies a smooth extension of the coordinate disc. A quadratic
flattening of the product-circle boundary has identity fibre derivative and an exact
pointwise boundary equivalence. The ambient Sobolev inverse function theorem therefore
constructs the normalized boundary chart.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti Topology
open scoped ComplexConjugate ENNReal NNReal ContDiff Manifold

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3000000

private local instance {n : ℕ} : Module ℝ (Fin n → ℂ) :=
  Module.restrictScalars ℝ ℂ (Fin n → ℂ)

private local instance {n : ℕ} : NormedSpace ℝ (Fin n → ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Fin n → ℂ)

local notation "Iℂ" => 𝓘(ℂ, ℂ)

private theorem contMDiff_hemisphereChart_symm (b : Bool) :
    ContMDiff Iℂ Iℂ 2 (hemisphereChart b).symm := by
  cases b
  · have h : ((hemisphereChart false).symm : ℂ → OnePoint ℂ) =
        fun z : ℂ ↦ (z : OnePoint ℂ) := funext OnePoint.affineChart_symm_apply
    rw [h]
    exact (OnePoint.contMDiff_coe (𝕜 := ℂ)).of_le (by simp)
  · exact OnePoint.contMDiff_invChart_symm.of_le (by simp)

private theorem contMDiffAt_hemisphereChart (b : Bool) {x : OnePoint ℂ}
    (hx : x ∈ (hemisphereChart b).source) :
    ContMDiffAt Iℂ Iℂ 2 (hemisphereChart b) x := by
  have hatlas : hemisphereChart b ∈ IsManifold.maximalAtlas Iℂ 2 (OnePoint ℂ) := by
    cases b
    · exact OnePoint.affineChart_mem_maximalAtlas
    · exact OnePoint.invChart_mem_maximalAtlas
  exact (contMDiffOn_of_mem_maximalAtlas hatlas).contMDiffAt
    ((hemisphereChart b).open_source.mem_nhds hx)

private theorem exists_hemisphereCoordinates_extension {n : ℕ} (u : EquatorTorusDisc n)
    (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) (b : Fin n → Bool)
    (hsrc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, u j z ∈ (hemisphereChart (b j)).source) :
    ∃ f : ℂ → Fin n → ℂ, ContDiff ℝ 2 f ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, f z = hemisphereDiscChartCoordinates u b z := by
  obtain ⟨hactive, hconst⟩ := u.exists_coordinate_normalForm v hu
  have hfactor (j : Fin n) : ∃ F : ℂ → ℂ,
      (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, F z = hemisphereChart (b j) (u j z) := by
    by_cases hj : j = v.1
    · subst j
      obtain ⟨c, a, hca⟩ := hactive
      let F : ℂ → ℂ := fun z ↦ hemisphereChart (b v.1)
        ((hemisphereChart v.2).symm ((c : ℂ) * blaschkeFactor (a : ℂ) z))
      have hF (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
          F z = hemisphereChart (b v.1) (u v.1 z) := by
        rw [hca hz, Function.comp_apply, EquatorDisc.standard_apply]
      refine ⟨F, ?_, hF⟩
      intro z hz
      have hd : 1 - conj (a : ℂ) * z ≠ 0 :=
        one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.1 hz) a.norm_lt_one
      have hrat : ContDiffAt ℂ 2 (blaschkeFactor (a : ℂ)) z := by
        have heq : blaschkeFactor (a : ℂ) = fun z ↦ (z - a) / (1 - conj (a : ℂ) * z) :=
          funext (blaschkeFactor_of_norm_lt_one a.norm_lt_one)
        rw [heq]
        exact (contDiffAt_id.sub contDiffAt_const).div
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hd
      have hp : (hemisphereChart v.2).symm ((c : ℂ) * blaschkeFactor (a : ℂ) z) ∈
          (hemisphereChart (b v.1)).source := by
        have h := hsrc v.1 z hz
        rwa [hca hz, Function.comp_apply, EquatorDisc.standard_apply] at h
      exact ((contMDiffAt_hemisphereChart (b v.1) hp).comp z
        ((contMDiff_hemisphereChart_symm v.2).contMDiffAt.comp z
          ((contDiffAt_const.mul hrat).contMDiffAt))).contDiffAt.restrict_scalars ℝ
    · obtain ⟨c, hc⟩ := hconst j hj
      refine ⟨fun _ ↦ hemisphereChart (b j) ((c : ℂ) : OnePoint ℂ),
        fun _ _ ↦ contDiffAt_const, fun z hz ↦ ?_⟩
      rw [hc hz]
      rfl
  choose F hF hEq using hfactor
  have hext (j : Fin n) := (isCompact_closedBall (0 : ℂ) 1).exists_contDiff_eventuallyEq
    2 (hF j)
  choose f hf _ hnear using hext
  refine ⟨fun z j ↦ f j z, contDiff_pi.2 hf, fun z hz ↦ funext fun j ↦ ?_⟩
  exact (hnear j z hz).self_of_nhds.trans (hEq j z hz)

private theorem tangentLine_iff (c : Circle) (v : ℂ) :
    v ∈ equatorTangentLine c ↔ (c : ℂ).re * v.re + (c : ℂ).im * v.im = 0 := by
  have hc : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using
      (show Complex.normSq (c : ℂ) = 1 by simp [← Complex.sq_norm])
  rw [equatorTangentLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro h
    refine ⟨(c : ℂ).re * v.im - (c : ℂ).im * v.re, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination v.re * hc - (c : ℂ).re * h
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination v.im * hc - (c : ℂ).im * h

private theorem quadratic_circle_flatten (c : Circle) (v : ℂ) :
    v + (Complex.normSq v / 2) • (c : ℂ) ∈ equatorTangentLine c ↔
      ‖(c : ℂ) + v‖ = 1 := by
  have hc : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using
      (show Complex.normSq (c : ℂ) = 1 by simp [← Complex.sq_norm])
  have hnorm : ‖(c : ℂ) + v‖ = 1 ↔ Complex.normSq ((c : ℂ) + v) = 1 := by
    rw [← Complex.sq_norm]
    constructor <;> intro h <;> nlinarith [norm_nonneg ((c : ℂ) + v)]
  rw [tangentLine_iff, hnorm]
  have hd : (c : ℂ).re * (v + (Complex.normSq v / 2) • (c : ℂ)).re +
      (c : ℂ).im * (v + (Complex.normSq v / 2) • (c : ℂ)).im =
        (c : ℂ).re * v.re + (c : ℂ).im * v.im + Complex.normSq v / 2 := by
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (Complex.normSq v / 2) * hc
  rw [hd]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  constructor <;> intro h <;> nlinarith [hc]

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private theorem cliffordChart_of_extension (hp : 2 < p) {n : ℕ}
    (c : Fin n → Circle → Circle) (f : ℂ → Fin n → ℂ) (hf : ContDiff ℝ 2 f)
    (a : boundaryMapSet hp (cliffordChartLagrangian n))
    (ha : ∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = f z)
    (hc : ∀ j (w : Circle), f w j = (c j w : ℂ)) :
    ∃ e : OpenPartialHomeomorph (boundaryModel hp (hemisphereTangentPlanes c))
        (boundaryMapSet hp (cliffordChartLagrangian n)),
      0 ∈ e.source ∧ e 0 = a ∧ ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (hemisphereTangentPlanes c)).subtypeL 0 := by
  let g : ℂ × (Fin n → ℂ) → Fin n → ℂ :=
    fun x j ↦ x.2 j + (Complex.normSq (x.2 j) / 2) • f x.1 j
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_pi.2
    intro j
    have hv : ContDiff ℝ 2 (fun x : ℂ × (Fin n → ℂ) ↦ x.2 j) :=
      contDiff_pi.1 contDiff_snd j
    have hq : ContDiff ℝ 2 (fun x : ℂ × (Fin n → ℂ) ↦ Complex.normSq (x.2 j)) := by
      simp only [Complex.normSq_apply]
      exact ((Complex.reCLM.contDiff.comp hv).mul (Complex.reCLM.contDiff.comp hv)).add
        ((Complex.imCLM.contDiff.comp hv).mul (Complex.imCLM.contDiff.comp hv))
    exact hv.add ((hq.div_const 2).smul ((contDiff_pi.1 hf j).comp contDiff_fst))
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, g (z, 0) = 0 := by
    intro z _
    ext j
    simp [g]
  have hnorm : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivAt (fun v ↦ g (z, v)) (ContinuousLinearMap.id ℝ (Fin n → ℂ)) 0 := by
    intro z _
    apply hasFDerivAt_pi'.2
    intro j
    let P : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
    have hP : HasFDerivAt (fun v : Fin n → ℂ ↦ v j) P 0 := P.hasFDerivAt
    have hr := Complex.reCLM.hasFDerivAt.comp 0 hP
    have hi := Complex.imCLM.hasFDerivAt.comp 0 hP
    have hq : HasFDerivAt (fun v : Fin n → ℂ ↦ Complex.normSq (v j))
        (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
      simpa only [Complex.normSq_apply, Pi.zero_apply, Complex.zero_re, Complex.zero_im,
        zero_smul, add_zero, Pi.add_def, Pi.mul_def, Function.comp_def,
        Complex.reCLM_apply, Complex.imCLM_apply] using (hr.mul hr).add (hi.mul hi)
    have hhalf : HasFDerivAt (fun v : Fin n → ℂ ↦ Complex.normSq (v j) / 2)
        (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
      simpa only [div_eq_mul_inv, smul_zero] using hq.mul_const ((2 : ℝ)⁻¹)
    have h := hP.add (hhalf.smul_const (f z j))
    simpa only [g, Pi.add_def, ContinuousLinearMap.zero_smulRight, add_zero,
      ContinuousLinearMap.comp_id, P] using h
  apply exists_boundaryChart_of_flattening hp _ _ a g hg hzero hnorm
  intro w v
  simp only [hemisphereTangentPlanes, Submodule.mem_pi, mem_univ, forall_const,
    cliffordChartLagrangian, mem_ofPred_eq, Pi.add_apply, ha, circleInclusion]
  apply forall_congr'
  intro j
  simpa only [g, hc] using quadratic_circle_flatten (c j w) (v j)

/-- Every hemisphere disc has a normalized `C¹` Sobolev chart in any covering hemisphere
coordinates, with the exact continuous representative at the origin. -/
theorem exists_hemisphereDisc_boundaryChart (hp : 2 < p) {n : ℕ}
    (u : EquatorTorusDisc n) (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v)
    (b : Fin n → Bool) (c : Fin n → Circle → Circle)
    (hsrc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, u j z ∈ (hemisphereChart (b j)).source)
    (hc : ∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) :
    ∃ e : OpenPartialHomeomorph (boundaryModel hp (hemisphereTangentPlanes c))
        (boundaryMapSet hp (cliffordChartLagrangian n)),
      0 ∈ e.source ∧ ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (hemisphereTangentPlanes c)).subtypeL 0 ∧
      ∀ z : closedBall (0 : ℂ) 1,
        representativeL hp (e 0).1 z = hemisphereDiscChartCoordinates u b z := by
  obtain ⟨f, hf, hfu⟩ := exists_hemisphereCoordinates_extension u v hu b hsrc
  obtain ⟨s, hs, _⟩ := exists_of_contDiff (p := (p : ℝ≥0∞)) (hf.of_le (by norm_num))
  have hrep (z : closedBall (0 : ℂ) 1) : representativeL hp s z = f z :=
    representativeL_eq_of_ae_eq hp s hf.continuous.continuousOn hs z
  let a : boundaryMapSet hp (cliffordChartLagrangian n) := ⟨s, fun w j ↦ by
    rw [hrep]
    change ‖f (w : ℂ) j‖ = 1
    rw [hfu w (sphere_subset_closedBall w.2)]
    exact norm_hemisphereChart_eq_one (b j) ((u j).boundary w w.2)⟩
  have hfc (j : Fin n) (w : Circle) : f w j = (c j w : ℂ) := by
    rw [hfu w (sphere_subset_closedBall w.2)]
    exact hc j w
  obtain ⟨e, h0, hbase, hC, hlin⟩ := cliffordChart_of_extension hp c f hf a hrep hfc
  refine ⟨e, h0, hC, hlin, fun z ↦ ?_⟩
  rw [hbase]
  exact (hrep z).trans (hfu z z.2)

/-- Every parametrized hemisphere disc has the actual surjective Fredholm linearization
of index `n + 2` and local moduli charts of that real dimension. -/
theorem hemisphereDisc_moduli (hp : 2 < p) {n : ℕ} (u : EquatorTorusDisc n)
    (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) :
    ∃ (b : Fin n → Bool) (c : Fin n → Circle → Circle)
      (e : OpenPartialHomeomorph (boundaryModel hp (hemisphereTangentPlanes c))
        (boundaryMapSet hp (cliffordChartLagrangian n))),
      (∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, u j z ∈ (hemisphereChart (b j)).source) ∧
      (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
      0 ∈ e.source ∧
      (∀ z : closedBall (0 : ℂ) 1,
        representativeL hp (e 0).1 z = hemisphereDiscChartCoordinates u b z) ∧
      let D := boundaryDbarL hp id (hemisphereTangentPlanes c)
      let F := hemisphereDiscNonlinearDbar hp c e
      ContDiffOn ℝ 1 F e.source ∧ HasFDerivAt F D 0 ∧
      Function.Surjective D ∧ D.IsFredholm ∧ D.index = (n : ℤ) + 2 ∧
      (HasBoundaryModuliSlice (hp := hp) (Λ := hemisphereTangentPlanes c)
        (cliffordChartLagrangian n) (e 0) ∧ Module.finrank ℝ D.ker = n + 2) ∧
      HasDiscZeroChart (hp := hp) (Λ := hemisphereTangentPlanes c)
        (fun ξ ↦ (e ξ).1) (n + 2) := by
  obtain ⟨b, c, hsrc, hc, hmod⟩ := hemisphereDisc_moduli_of_chart hp u v hu
  obtain ⟨e, h0, hC, hlin, hbase⟩ :=
    exists_hemisphereDisc_boundaryChart hp u v hu b c hsrc hc
  exact ⟨b, c, e, hsrc, hc, h0, hbase, hmod e h0 hC hlin hbase⟩

end JainFirst.DiscSobolev
