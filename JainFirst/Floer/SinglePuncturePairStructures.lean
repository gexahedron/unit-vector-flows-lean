module

public import JainFirst.Floer.AffinePreparedPairStructures
public import JainFirst.Floer.StableEndPerturbations
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Floer.UnaryStripPerturbations

/-! The one-marked disc with a genuine compatible pair path on its outgoing end. -/

public noncomputable section

open Bundle Complex Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer.StableEndHamiltonians.RadialEnds

open UnaryStrip JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {d : PolygonDomain 0} (C : RadialEnds d)

private def singleWeight (z : ℂ) (i : Fin 2) : ℝ :=
  ![1 - endBump (d.puncture 0) C.radius z, endBump (d.puncture 0) C.radius z] i

private theorem singleWeight_nonneg (z : ℂ) (i : Fin 2) : 0 ≤ C.singleWeight z i := by
  fin_cases i
  · exact sub_nonneg.mpr baseBump.le_one
  · exact baseBump.nonneg

private theorem singleWeight_sum (z : ℂ) : ∑ i, C.singleWeight z i = 1 := by
  rw [Fin.sum_univ_two]
  change 1 - endBump (d.puncture 0) C.radius z + endBump (d.puncture 0) C.radius z = 1
  rw [sub_add_cancel]

private def singlePath (P : StripData form) (J₀ : SmoothAlmostComplexStructure I M) (z : ℂ) (i : Fin 2) :
    SmoothAlmostComplexStructure I M :=
  ![J₀, P.complexStructure.freezeSmooth (endTime d 0 z)] i

omit [FiniteDimensional ℝ E] in
private theorem singlePath_compatible (P : StripData form) (h₀ : form.Compatible J₀) (z : ℂ) (i : Fin 2) :
    form.Compatible (singlePath (d := d) P J₀ z i) := by
  fin_cases i
  · exact h₀
  · exact freeze_compatible P _

private def singleStructure (P : StripData form) (h₀ : form.Compatible J₀) (z : ℂ) :
    SmoothAlmostComplexStructure I M :=
  compatibleStructureBlend h₀ (singlePath (d := d) P J₀ z) (singlePath_compatible (d := d) P h₀ z)
    (C.singleWeight z) (C.singleWeight_nonneg z) (C.singleWeight_sum z)

private theorem singleStructure_far (P : StripData form) (h₀ : form.Compatible J₀) {z : ℂ}
    (hz : 3 * C.radius ≤ dist z (d.puncture 0)) : C.singleStructure P h₀ z = J₀ := by
  have h := endBump_zero C.radius_pos hz
  unfold singleStructure
  change compatibleStructureBlend _ _ _ _ _ _ = singlePath (d := d) P J₀ z 0
  refine compatibleStructureBlend_eq_single _ _ _ _ _ _ 0 ?_ ?_
  · change 1 - endBump _ _ _ = 1
    rw [h, sub_zero]
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact h

private theorem singleStructure_compatible (P : StripData form) (h₀ : form.Compatible J₀) (z : ℂ) :
    form.Compatible (C.singleStructure P h₀ z) := by
  unfold singleStructure
  apply compatibleStructureBlend_compatible

private theorem singleStructure_contMDiffAt (P : StripData form) (h₀ : form.Compatible J₀)
    {p : ℂ × M} (hp : p.1 ∈ d.surface) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 ((C.singleStructure P h₀ q.1).toEndomorphism q.2)) p := by
  by_cases hnear : dist p.1 (d.puncture 0) ≤ 3 * C.radius
  · unfold singleStructure
    refine compatibleStructureBlend_contMDiffAt h₀ (fun i (q : ℂ × M) ↦ singlePath (d := d) P J₀ q.1 i)
      (fun i q ↦ singlePath_compatible (d := d) P h₀ q.1 i) (fun i q ↦ C.singleWeight q.1 i)
      (fun i q ↦ C.singleWeight_nonneg q.1 i) (fun q ↦ C.singleWeight_sum q.1)
      contMDiffAt_snd (fun i ↦ ?_) (fun i ↦ ?_)
    · have hB : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
          (fun q : ℂ × M ↦ endBump (d.puncture 0) C.radius q.1) p :=
        (endBump_contDiff (d.puncture 0) C.radius).contDiffAt.contMDiffAt.comp p contMDiffAt_fst
      fin_cases i
      · exact contMDiffAt_const.sub hB
      · exact hB
    · fin_cases i
      · exact J₀.toEndomorphism.contMDiff.contMDiffAt.comp p contMDiffAt_snd
      · have ht : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ endTime d 0 q.1) p :=
          (endTime_contDiffAt d 0 hp (hnear.trans_lt C.radius_lt)).contMDiffAt.comp p contMDiffAt_fst
        have h := P.complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp p (ht.prodMk contMDiffAt_snd)
        change ContMDiffAt (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun q : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
            (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
            q.2 ((P.complexStructure.freezeSmooth (endTime d 0 q.1)).toEndomorphism q.2)) p
        simpa only [freezeSmooth_endomorphism, Function.comp_def] using h
  · let U : Set (ℂ × M) := {q | 3 * C.radius < dist q.1 (d.puncture 0)}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_fst.dist continuous_const)
    have hpU : p ∈ U := lt_of_not_ge hnear
    refine (J₀.toEndomorphism.contMDiff.contMDiffAt.comp p contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hpU] with q hq
    rw [C.singleStructure_far P h₀ (show 3 * C.radius < dist q.1 (d.puncture 0) from hq).le]
    rfl

private theorem singleStructure_chart (P : StripData form) (h₀ : form.Compatible J₀)
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide ((0 : Fin 1) = 0))) :
    C.singleStructure P h₀ ((C.chart 0).toFun p) = P.complexStructure.freezeSmooth p.2 := by
  let z := (C.chart 0).toFun p
  have hB := endBump_one C.radius_pos (C.image_close 0 p hp)
  have ht := endTime_chart C 0 hp
  change C.singleStructure P h₀ z = _
  rw [← ht]
  unfold singleStructure
  change compatibleStructureBlend _ _ _ _ _ _ = singlePath (d := d) P J₀ z 1
  refine compatibleStructureBlend_eq_single _ _ _ _ _ _ 1 ?_ ?_
  · exact hB
  · intro i hi
    fin_cases i
    · change 1 - endBump _ _ _ = 0
      rw [hB, sub_self]
    · exact (hi rfl).elim

private theorem singleStructure_boundary (P : StripData form) (h₀ : form.Compatible J₀)
    (hP₀ : ∀ x, P.complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hP₁ : ∀ x, P.complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) :
    C.singleStructure P h₀ z = J₀ := by
  by_cases hnear : dist z (d.puncture 0) ≤ 3 * C.radius
  · have hloc := rotation_mem_surface d 0 hz (hnear.trans_lt C.radius_lt)
    have hlocB := rotation_mem_boundary d 0 hb
    have ht : endTime d 0 z = 0 ∨ endTime d 0 z = 1 := by
      rcases unaryTime_boundary canonicalDomain hloc hlocB with h | h
      · exact Or.inr (by simp [endTime, h])
      · exact Or.inl (by simp [endTime, h])
    ext x v
    change (C.singleStructure P h₀ z).toEndomorphism x v = J₀.toEndomorphism x v
    congr 1
    unfold singleStructure
    apply compatibleStructureBlend_endomorphism_eq_ref
    intro i _
    fin_cases i
    · rfl
    · change (P.complexStructure.freezeSmooth (endTime d 0 z)).toEndomorphism x = _
      rcases ht with h | h
      · rw [h, freezeSmooth_endomorphism, hP₀]
      · rw [h, freezeSmooth_endomorphism, hP₁]
  · exact C.singleStructure_far P h₀ (le_of_not_ge hnear)

/-- Actual one-puncture perturbations using the selected pair's end path. -/
def singlePuncturePolygonData (P : StripData form) (h₀ : form.Compatible J₀) :
    PolygonData d form where
  __ := polygonData C (fun _ ↦ P) J₀ h₀
  complexStructure := C.singleStructure P h₀
  smoothStructure := fun _ hp ↦ (C.singleStructure_contMDiffAt P h₀ hp.1).contMDiffWithinAt
  compatible z _ := C.singleStructure_compatible P h₀ z

/-- Literal Hamiltonian and structure equalities on the single outgoing half-strip. -/
theorem singlePuncturePolygonData_matchesEnd (P : StripData form) (h₀ : form.Compatible J₀)
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip true) (x : M) :
    let D := C.singlePuncturePolygonData P h₀
    let A := D.endChart 0
    (∀ v : ℝ × ℝ, D.hamiltonianForm (A.toFun p) x
      (fderivWithin ℝ A.toFun (endHalfStrip true) p v) = v.2 * P.hamiltonian (p.2, x)) ∧
    (D.complexStructure (A.toFun p)).toEndomorphism x = P.complexStructure.tangentEndomorphism (p.2, x) := by
  dsimp only
  refine ⟨fun v ↦ ?_, ?_⟩
  · let z := (C.chart 0).toFun p
    let w := fderivWithin ℝ (C.chart 0).toFun (endHalfStrip true) p v
    rw [PolygonData.hamiltonianForm_apply]
    change w.re * (polygonData C (fun _ ↦ P) J₀ h₀).hamiltonianReal z x +
      w.im * (polygonData C (fun _ ↦ P) J₀ h₀).hamiltonianImag z x = _
    rw [polygonData_eval]
    change (∑ j : Fin 1, endCovector (d := d) (fun _ ↦ P) C.radius j z x) w = _
    rw [Fin.sum_univ_one, endCovector, smul_apply, smul_eq_mul]
    rw [endBump_one C.radius_pos (C.image_close 0 p hp), one_mul, endTime_chart C 0 hp]
    change P.hamiltonian (p.2, x) * fderiv ℝ (endTime d 0) z w = _
    rw [show fderiv ℝ (endTime d 0) z w = v.2 from endTime_differential_chart C 0 hp v]
    exact mul_comm _ _
  · change (C.singleStructure P h₀ ((C.chart 0).toFun p)).toEndomorphism x = _
    rw [C.singleStructure_chart P h₀ hp, freezeSmooth_endomorphism]

theorem singlePuncturePolygonData_boundary (P : StripData form) (h₀ : form.Compatible J₀)
    (hP₀ : ∀ x, P.complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hP₁ : ∀ x, P.complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    {z : ℂ} (hz : z ∈ d.side 0) (x : M) :
    let D := C.singlePuncturePolygonData P h₀
    D.complexStructure z = J₀ ∧ D.hamiltonianForm z x (Complex.I * z) = 0 := by
  have hb : z ∈ discBoundary := by
    obtain ⟨θ, _, rfl⟩ := hz
    exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
  dsimp only
  refine ⟨C.singleStructure_boundary P h₀ hP₀ hP₁ (d.side_subset_surface 0 hz) hb, ?_⟩
  rw [PolygonData.hamiltonianForm_apply]
  exact polygonData_zeroBoundary C (fun _ ↦ P) J₀ h₀ 0 hz x

end JainFirst.Floer.StableEndHamiltonians.RadialEnds

