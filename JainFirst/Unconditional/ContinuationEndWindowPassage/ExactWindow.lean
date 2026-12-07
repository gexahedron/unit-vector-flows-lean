module

public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
import all JainFirst.StripBubble2Native
import all JainFirst.Floer.Strip

/-! Local ordinary equation, brane traces, and relative-ball mass of the
unchanged continuation strip in an exact endpoint window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Exact endpoint coefficients give the intrinsic native equation at every
interior point in that window, without claiming a global ordinary strip. -/
theorem shifted_intrinsic_equation (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} (hD : D.ExactOnStripData P A) (a : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (hza : z.1 + a ∈ A) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (P.domainStructure z (stripMap (compactStripShift a u.map) z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ P.hamiltonian (w.2, x))
        (stripMap (compactStripShift a u.map)) z).toLinearMap := by
  have h := eq_neg_of_add_eq_zero_left (u.compactStripShift_equation_onEnd hD a z hz hza)
  have heq : stripTimeDerivative P (compactStripShift a u.map) z =
      P.complexStructure.tangentEndomorphism (z.2, stripMap (compactStripShift a u.map) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (compactStripShift a u.map)) z (1, 0)) := by
    rw [h, map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]
  rw [isComplexLinearMap_stdComplexLine_iff]
  simpa only [ContinuousLinearMap.coe_coe,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag,
    SmoothTwoForm.perturbedMFDeriv_apply, Pi.zero_apply, zero_smul, one_smul,
    SmoothTwoForm.hamiltonianVectorField_const, sub_zero, stdComplexLineReal_eq,
    stdComplexLineImag_eq, StripData.domainStructure,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freeze_apply, stripTimeDerivative] using heq

/-- The lower brane readback is local in length, so it does not identify
the continuation tracks with a fixed pair outside the selected window. -/
theorem shifted_at_lower (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} {L : Set M} (hL : ∀ s ∈ A, lower (stripParameter s) = L)
    (a : ℝ) {z : ℝ × ℝ} (hz : z.2 = 0) (hza : z.1 + a ∈ A) :
    stripMap (compactStripShift a u.map) z ∈ L := by
  rw [stripMap_compactStripShift, stripMap, hz]
  have h0 : chordParameter 0 = chordStart := by apply Subtype.ext; simp [chordParameter]
  rw [h0, ← hL _ hza]
  exact u.atLower _

/-- The upper trace satisfies the original upper brane wherever the shifted
upper track has exactly that label. -/
theorem shifted_at_upper (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} {L : Set M} (hL : ∀ s ∈ A, upper (stripParameter s) = L)
    (a : ℝ) {z : ℝ × ℝ} (hz : z.2 = 1) (hza : z.1 + a ∈ A) :
    stripMap (compactStripShift a u.map) z ∈ L := by
  rw [stripMap_compactStripShift, stripMap, hz]
  have h1 : chordParameter 1 = chordFinish := by apply Subtype.ext; simp [chordParameter]
  rw [h1, ← hL _ hza]
  exact u.atUpper _

/-- The endpoint density is integrable on the actual closed window: the two
boundary lines are null and the interior integral is a translated part of the
original continuation mass. -/
theorem shifted_density_integrable (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} (hD : D.ExactOnStripData P A) (a : ℝ) {W : Set (ℝ × ℝ)}
    (hW : MeasurableSet W) (hS : W ⊆ closedStrip) (hA : ∀ z ∈ W, z.1 + a ∈ A) :
    IntegrableOn (stripDensity P (compactStripShift a u.map)) W := by
  let T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.addRight (a, 0)
  have hV : MeasurePreserving T volume volume := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h
    convert h using 1
    ext z <;> simp [T]
  have hT : T '' (W ∩ openStrip) ⊆ openStrip := by
    rintro z ⟨q, hq, rfl⟩
    change q.2 + 0 ∈ Ioo (0 : ℝ) 1
    rw [add_zero]
    exact hq.2
  have hBase := (hV.integrableOn_image T.measurableEmbedding).1
    (u.finiteEnergy.mono_set hT)
  have hInside : IntegrableOn (stripDensity P (compactStripShift a u.map)) (W ∩ openStrip) :=
    hBase.congr_fun
      (fun z hz ↦ (u.compactStripShift_density_onEnd hD a z hz.2 (hA z hz.1)).symm)
      (hW.inter (isOpen_Ioo.preimage continuous_snd).measurableSet)
  refine hInside.mono_set_ae ?_
  filter_upwards [closedStrip_ae_le_openStrip hS] with z hz hzW
  exact ⟨hzW, hz hzW⟩

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_intrinsic_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_intrinsic_equation

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_at_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_at_lower

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_at_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_at_upper

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_density_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_density_integrable
