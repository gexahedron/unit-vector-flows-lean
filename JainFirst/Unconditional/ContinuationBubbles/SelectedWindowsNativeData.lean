module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCore
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeReadout
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ExactWindow
import all JainFirst.Floer.CompactStripShift
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The exact native local equation and original complex-source energy
for genuinely shifted continuation strips. Outside the exact end window
there is no claim that a shifted prelimit strip is autonomous. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationEndWindowPassage
  ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "SO" => {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- This is the original continuation density, extended by zero off the
open strip and horizontally moved to its actual selected coordinates. -/
def selectedShiftedBubbleDensity
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  continuationBubbleComplexDensity (u (σ n)) (z + (a n : ℂ))

theorem selectedShiftedBubbleDensity_at
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ SO) :
    selectedShiftedBubbleDensity u σ a n z =
      continuationDensity D (u (σ n)).map (L z + (a n,0)) := by
  have hShift : L (z + (a n : ℂ)) = L z + (a n,0) := by
    ext <;> simp
  have hz' : z + (a n : ℂ) ∈ L ⁻¹' openStrip := by
    change (L (z + (a n : ℂ))).2 ∈ Ioo (0 : ℝ) 1
    rw [hShift]
    simpa using hz
  rw [selectedShiftedBubbleDensity,continuationBubbleComplexDensity,indicator_of_mem hz']
  simp only [Function.comp_apply,hShift]

theorem selected_shifted_bubble_density_control
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) :
    Integrable (selectedShiftedBubbleDensity u σ a n) ∧
      (∀ z, 0 ≤ selectedShiftedBubbleDensity u σ a n z) ∧
      ∀ U : Set ℂ, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ (u (σ n)).energy := by
  let T : ℂ ≃ₜ ℂ := Homeomorph.addRight (a n : ℂ)
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume _
  have hInt := hT.integrable_comp_emb T.measurableEmbedding
    |>.2 (continuationBubbleComplexDensity_integrable (u (σ n)))
  have hPos (z : ℂ) : 0 ≤ selectedShiftedBubbleDensity u σ a n z :=
    continuationBubbleComplexDensity_nonneg (u (σ n)) _
  refine ⟨hInt,hPos,fun U ↦ ?_⟩
  have hEq : (∫ z, selectedShiftedBubbleDensity u σ a n z) = (u (σ n)).energy := by
    calc
      _ = ∫ z, continuationBubbleComplexDensity (u (σ n)) z :=
        hT.integral_comp T.measurableEmbedding _
      _ = (u (σ n)).energy := by
        simpa only [preimage_univ,setIntegral_univ,univ_inter,ContinuationStrip.energy] using
          continuationBubbleComplexDensity_integral (u (σ n)) univ
  rw [← hEq]
  have hIn : Integrable (selectedShiftedBubbleDensity u σ a n) := hInt
  simpa only [setIntegral_univ] using
    (setIntegral_mono_set (s := U) (t := univ) hIn.integrableOn (Eventually.of_forall hPos)
      (Eventually.of_forall fun _ _ ↦ mem_univ _))

/-- At the zero-shift central level the actual original comparison satisfies
the exact local equation and original physical density, without autonomy. -/
theorem selected_bubble_central_native_data
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (n : ℕ) {z : ℂ} (hz : z ∈ SO) :
    let w := selectedBubbleWindowMap u σ (fun _ ↦ 0) n
    LocalContinuationEquation D w (L z) ∧
      selectedShiftedBubbleDensity u σ (fun _ ↦ 0) n z = localContinuationDensity D w (L z) := by
  simp only [selectedBubbleWindowMap_zero]
  refine ⟨(u (σ n)).timeDerivative_eq_complexStructure (z := L z) hz,?_⟩
  have h := selectedShiftedBubbleDensity_at u σ (fun _ ↦ 0) n hz
  rw [show L z + (0,0) = L z from add_zero _] at h
  simpa only [localContinuationDensity,continuationDensity,continuationTimeDerivative] using h

/-- The original source is translated, not replaced by a globally
autonomous strip. Only within the selected exact collar are the native
autonomous equation and its original physical density read back. -/
theorem selected_bubble_native_data_at_exact_end
    {P : StripData form}
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ)
    {A : Set ℝ} (hExact : D.ExactOnStripData P A)
    {z : ℂ} (hz : z ∈ SO) (hza : (L z).1 + a n ∈ A) :
    let w := selectedBubbleWindowMap u σ a n
    let D' := ContinuationData.ofStripData P
    LocalContinuationEquation D' w (L z) ∧
      selectedShiftedBubbleDensity u σ a n z = localContinuationDensity D' w (L z) := by
  change LocalContinuationEquation (ContinuationData.ofStripData P)
    (stripMap (compactStripShift (a n) (u (σ n)).map)) (L z) ∧ _
  have h := (u (σ n)).compactStripShift_equation_onEnd hExact (a n) (L z) hz hza
  let D' := ContinuationData.ofStripData P
  let w := stripMap (compactStripShift (a n) (u (σ n)).map)
  let q := L z
  have he : mfderiv 𝓘(ℝ,R2) I w q (1,0) +
      D'.complexStructure.tangentEndomorphism (q,w q)
        (mfderiv 𝓘(ℝ,R2) I w q (0,1) -
          form.hamiltonianVectorField (fun x ↦ D'.hamiltonian (q,x)) (w q)) = 0 := by
    simpa only [D',w,q,ContinuationData.ofStripData,stripTimeDerivative,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply,ContMDiffMap.coeFn_mk] using h
  refine ⟨?_,?_⟩
  · change LocalContinuationEquation D' w q
    unfold LocalContinuationEquation
    rw [eq_neg_of_add_eq_zero_left he,map_neg,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,neg_neg]
  · rw [selectedShiftedBubbleDensity_at u σ a n hz]
    change _ = stripDensity P (compactStripShift (a n) (u (σ n)).map) (L z)
    exact ((u (σ n)).compactStripShift_density_onEnd hExact (a n) (L z) hz hza).symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selectedShiftedBubbleDensity_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selectedShiftedBubbleDensity_at

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_shifted_bubble_density_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_shifted_bubble_density_control

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_bubble_central_native_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_bubble_central_native_data

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_bubble_native_data_at_exact_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_bubble_native_data_at_exact_end
