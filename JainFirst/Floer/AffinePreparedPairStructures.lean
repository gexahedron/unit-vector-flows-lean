module

public import JainFirst.Floer.CompatibleStructureBlend
public import JainFirst.Floer.AffinePreparedHamiltonians
public import JainFirst.Floer.AffinePreparedHamiltonianBoundary
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations

/-! Actual affine component perturbations with their prescribed time-dependent pair structures. -/

public noncomputable section

open Bundle Complex Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer Floer.UnaryStrip Floer.CayleyEnds

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

private theorem cap_nonneg (i : Fin n) (z : ℂ) : 0 ≤ R.cap i z := capBump.nonneg

private theorem cap_le_one (i : Fin n) (z : ℂ) : R.cap i z ≤ 1 := capBump.le_one

private theorem cap_zero_of_other (z : ℂ) {i j : Fin n} (hij : i ≠ j) (hi : R.cap i z ≠ 0) :
    R.cap j z = 0 := by
  by_contra hj
  let w := outputHalfPlaneCoordinate d z
  have hlt (k : Fin n) (hk : R.cap k z ≠ 0) :
      ‖w - (finiteCoordinate d k : ℂ)‖ < 2 * R.input k :=
    lt_of_not_ge fun h ↦ hk (R.cap_zero k h)
  have ht := norm_add_le ((finiteCoordinate d i : ℂ) - w) (w - (finiteCoordinate d j : ℂ))
  rw [sub_add_sub_cancel, norm_sub_rev (finiteCoordinate d i : ℂ) w] at ht
  linarith [hlt i hi, hlt j hj, R.input_separated i j hij]

private theorem sum_cap_le_one (z : ℂ) : (∑ i, R.cap i z) ≤ 1 := by
  classical
  by_cases h : ∃ i, R.cap i z ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact R.cap_le_one i z
    · intro j _ hji
      exact R.cap_zero_of_other z hji.symm hi
    · simp
  · have hz (i : Fin n) : R.cap i z = 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    simp [hz]

private def structureWeight (i : Fin (n + 1)) (z : ℂ) : ℝ :=
  Fin.cases (1 - ∑ j, R.cap j z) (fun j ↦ R.cap j z) i

private theorem structureWeight_nonneg (i : Fin (n + 1)) (z : ℂ) : 0 ≤ R.structureWeight i z := by
  cases i using Fin.cases with
  | zero => simpa only [structureWeight, Fin.cases_zero] using sub_nonneg.mpr (R.sum_cap_le_one z)
  | succ j => simpa only [structureWeight, Fin.cases_succ] using R.cap_nonneg j z

private theorem structureWeight_sum (z : ℂ) : ∑ i, R.structureWeight i z = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [structureWeight, Fin.cases_zero, Fin.cases_succ, sub_add_cancel]

private theorem structureWeight_contDiffAt (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.structureWeight i) z := by
  cases i using Fin.cases with
  | zero =>
    change ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 - ∑ j, R.cap j w) z
    exact (contDiffAt_const (c := (1 : ℝ))).sub (ContDiffAt.sum fun j _ ↦ R.cap_contDiffAt j hz)
  | succ j =>
    change ContDiffAt ℝ ∞ (R.cap j) z
    exact R.cap_contDiffAt j hz

omit [FiniteDimensional ℝ E] in
private theorem freeze_compatible (P : StripData form) (t : ℝ) :
    form.Compatible (P.complexStructure.freezeSmooth t) := by
  refine ⟨SmoothTwoForm.invariant_iff.mpr ?_, SmoothTwoForm.tames_iff.mpr ?_⟩
  · intro x u v
    change form.eval₂ x ((P.complexStructure.freezeSmooth t).toEndomorphism x u)
      ((P.complexStructure.freezeSmooth t).toEndomorphism x v) = _
    rw [freezeSmooth_endomorphism]
    exact P.invariant t x u v
  · intro x u hu
    change 0 < form.eval₂ x u ((P.complexStructure.freezeSmooth t).toEndomorphism x u)
    rw [freezeSmooth_endomorphism]
    exact P.tame t x u hu

private def pairAt (P : Fin (n + 1) → StripData form) (i : Fin (n + 1)) (z : ℂ) :
    SmoothAlmostComplexStructure I M :=
  (P i).complexStructure.freezeSmooth (affineNeckTime d (endReference hn i) z)

/-- The actual compatible target field with the prescribed pair path on every selected end. -/
def preparedStructure (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀) (z : ℂ) :
    SmoothAlmostComplexStructure I M :=
  compatibleStructureBlend h₀ (fun i ↦ pairAt (d := d) (hn := hn) P i z) (fun i ↦ freeze_compatible (P i) _)
    (fun i ↦ R.structureWeight i z) (fun i ↦ R.structureWeight_nonneg i z) (R.structureWeight_sum z)

theorem preparedStructure_compatible (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀) (z : ℂ) :
    form.Compatible (R.preparedStructure P h₀ z) := by
  unfold preparedStructure
  apply compatibleStructureBlend_compatible

theorem preparedStructure_contMDiffAt (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    {p : ℂ × M} (hp : p.1 ∈ d.surface) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((R.preparedStructure P h₀ p.1).toEndomorphism p.2)) p := by
  unfold preparedStructure
  refine compatibleStructureBlend_contMDiffAt h₀
    (fun i (q : ℂ × M) ↦ pairAt (d := d) (hn := hn) P i q.1) (fun i _ ↦ freeze_compatible (P i) _)
    (fun i q ↦ R.structureWeight i q.1) (fun i q ↦ R.structureWeight_nonneg i q.1)
    (fun q ↦ R.structureWeight_sum q.1) contMDiffAt_snd (fun i ↦ ?_) (fun i ↦ ?_)
  · exact (R.structureWeight_contDiffAt i hp).contMDiffAt.comp p contMDiffAt_fst
  · let T := affineNeckTime d (endReference hn i)
    have ht : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ T q.1) p :=
      (unaryTime_contDiffAt _ (surface_subset_affineNeck d _ hp)).contMDiffAt.comp p contMDiffAt_fst
    simpa only [pairAt, freezeSmooth_endomorphism, Function.comp_def, T] using
      ((P i).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp p (ht.prodMk contMDiffAt_snd))

theorem preparedStructure_smooth (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((R.preparedStructure P h₀ p.1).toEndomorphism p.2)) (d.surface ×ˢ univ) :=
  fun _ hp ↦ (R.preparedStructure_contMDiffAt P h₀ hp.1).contMDiffWithinAt

/-- Inside an input cap the structure is exactly its prescribed pair path. -/
theorem preparedStructure_input (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀) (i : Fin n)
    {z : ℂ} (hz : ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ R.input i) :
    R.preparedStructure P h₀ z = (P i.succ).complexStructure.freezeSmooth (affineNeckTime d i z) := by
  have hone := R.cap_one i hz
  have hzero (j : Fin n) (hj : j ≠ i) : R.cap j z = 0 :=
    R.cap_zero_of_other z hj.symm (by rw [hone]; norm_num)
  have hsum : ∑ j, R.cap j z = 1 := by
    rw [Finset.sum_eq_single i]
    · exact hone
    · exact fun j _ hj ↦ hzero j hj
    · simp
  unfold preparedStructure
  change compatibleStructureBlend _ _ _ _ _ _ = pairAt (d := d) (hn := hn) P i.succ z
  refine compatibleStructureBlend_eq_single _ _ _ _ _ _ i.succ ?_ ?_
  · simpa only [structureWeight, Fin.cases_succ] using hone
  · intro j hj
    cases j using Fin.cases with
    | zero => simp only [structureWeight, Fin.cases_zero, hsum, sub_self]
    | succ j => simpa only [structureWeight, Fin.cases_succ] using hzero j (fun h ↦ hj (congrArg Fin.succ h))

/-- Beyond the input caps the structure is exactly the prescribed outgoing pair path. -/
theorem preparedStructure_exterior (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    {z : ℂ} (hz : ∀ i, 2 * R.input i ≤ ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖) :
    R.preparedStructure P h₀ z = (P 0).complexStructure.freezeSmooth (affineNeckTime d ⟨0, hn⟩ z) := by
  have hzero (j : Fin n) : R.cap j z = 0 := R.cap_zero j (hz j)
  unfold preparedStructure
  change compatibleStructureBlend _ _ _ _ _ _ = pairAt (d := d) (hn := hn) P 0 z
  refine compatibleStructureBlend_eq_single _ _ _ _ _ _ 0 ?_ ?_
  · simp [structureWeight, hzero]
  · intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => simpa only [structureWeight, Fin.cases_succ] using hzero j

theorem preparedStructure_on_chart (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    R.preparedStructure P h₀ ((R.chart i).toFun p) = (P i).complexStructure.freezeSmooth p.2 := by
  have htime := R.time_on_chart i hp.2
  cases i using Fin.cases with
  | zero =>
    change affineNeckTime d ⟨0, hn⟩ ((R.chart 0).toFun p) = p.2 at htime
    rw [R.preparedStructure_exterior P h₀, htime]
    intro j
    rw [R.chart_apply 0 hp.2]
    let w := outputHalfPlaneCoordinate d (R.strip 0 p)
    have ht := norm_add_le (w - (finiteCoordinate d j : ℂ))
      ((finiteCoordinate d j : ℂ) - (affineOutputAnchor d hn : ℂ))
    rw [sub_add_sub_cancel] at ht
    linarith [R.output_displacement hp, R.output_wide j]
  | succ i =>
    change affineNeckTime d i ((R.chart i.succ).toFun p) = p.2 at htime
    rw [R.preparedStructure_input P h₀ i, htime]
    rw [R.chart_apply i.succ hp.2]
    exact R.input_displacement i (by simpa only [i.succ_ne_zero, decide_false] using hp)

/-- At a target point where all the pair paths agree with the reference on strip time,
the prepared structure also agrees with that reference. -/
theorem preparedStructure_endomorphism_eq_ref (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    {z : ℂ} (hz : z ∈ d.surface) (x : M)
    (hP : ∀ i t, t ∈ Icc (0 : ℝ) 1 → (P i).complexStructure.tangentEndomorphism (t, x) = J₀.toEndomorphism x) :
    (R.preparedStructure P h₀ z).toEndomorphism x = J₀.toEndomorphism x := by
  unfold preparedStructure
  apply compatibleStructureBlend_endomorphism_eq_ref
  intro i _
  rw [pairAt, freezeSmooth_endomorphism]
  exact hP i _ (unaryStripCoordinate_mem _ (surface_subset_affineNeck d _ hz))

/-- On the punctured circle, common pair endpoint structures give exactly the reference structure. -/
theorem preparedStructure_boundary (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    (hP₀ : ∀ i x, (P i).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hP₁ : ∀ i x, (P i).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) : R.preparedStructure P h₀ z = J₀ := by
  ext x v
  change (R.preparedStructure P h₀ z).toEndomorphism x v = J₀.toEndomorphism x v
  congr 1
  unfold preparedStructure
  apply compatibleStructureBlend_endomorphism_eq_ref
  intro i _
  rw [pairAt, freezeSmooth_endomorphism, affineNeckTime]
  rcases unaryTime_boundary _ (surface_subset_affineNeck d _ hz) hb with h | h
  · rw [h, hP₀]
  · rw [h, hP₁]

/-- Retain the actual selected charts and one-form and use the prescribed compatible pair paths. -/
def polygonDataWithPairStructures (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀) :
    PolygonData d form where
  __ := R.polygonData P J₀ h₀
  complexStructure := R.preparedStructure P h₀
  smoothStructure := R.preparedStructure_smooth P h₀
  compatible z _ := R.preparedStructure_compatible P h₀ z

@[simp] theorem polygonDataWithPairStructures_chart (P : Fin (n + 1) → StripData form)
    (h₀ : form.Compatible J₀) (i : Fin (n + 1)) :
    (R.polygonDataWithPairStructures P h₀).endChart i = R.chart i := by
  unfold polygonDataWithPairStructures
  exact R.polygonData_endChart P J₀ h₀ i

theorem polygonDataWithPairStructures_form (P : Fin (n + 1) → StripData form)
    (h₀ : form.Compatible J₀) (z : ℂ) (x : M) :
    (R.polygonDataWithPairStructures P h₀).hamiltonianForm z x = (R.polygonData P J₀ h₀).hamiltonianForm z x := by
  ext v
  rw [PolygonData.hamiltonianForm_apply, PolygonData.hamiltonianForm_apply]
  rfl

/-- The actual end equalities hold on each closed half-strip. -/
theorem polygonDataWithPairStructures_matchesEnds (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let D := R.polygonDataWithPairStructures P h₀
    let A := D.endChart i
    let S := endHalfStrip (decide (i = 0))
    (∀ v : ℝ × ℝ, D.hamiltonianForm (A.toFun p) x (fderivWithin ℝ A.toFun S p v) =
      v.2 * (P i).hamiltonian (p.2, x)) ∧
    (D.complexStructure (A.toFun p)).toEndomorphism x = (P i).complexStructure.tangentEndomorphism (p.2, x) := by
  dsimp only
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [polygonDataWithPairStructures_form, polygonDataWithPairStructures_chart]
    have h := R.polygonData_matchesEnds P J₀ h₀ i hp x v
    dsimp only at h
    rwa [R.polygonData_endChart P J₀ h₀ i] at h
  · rw [polygonDataWithPairStructures_chart]
    change (R.preparedStructure P h₀ ((R.chart i).toFun p)).toEndomorphism x = _
    rw [R.preparedStructure_on_chart P h₀ i hp, freezeSmooth_endomorphism]

theorem polygonDataWithPairStructures_boundary (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    (hP₀ : ∀ i x, (P i).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hP₁ : ∀ i x, (P i).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.side i) :
    (R.polygonDataWithPairStructures P h₀).complexStructure z = J₀ := by
  apply R.preparedStructure_boundary P h₀ hP₀ hP₁ (d.side_subset_surface i hz)
  obtain ⟨θ, _, rfl⟩ := hz
  exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)

theorem polygonDataWithPairStructures_zeroBoundary (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀)
    (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    (R.polygonDataWithPairStructures P h₀).hamiltonianForm z x (Complex.I * z) = 0 := by
  have hb : z ∈ discBoundary := by
    obtain ⟨θ, _, rfl⟩ := hz
    exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
  rw [R.polygonDataWithPairStructures_form P h₀]
  exact R.polygonData_zeroBoundary P J₀ h₀ (d.side_subset_surface i hz) hb x

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

