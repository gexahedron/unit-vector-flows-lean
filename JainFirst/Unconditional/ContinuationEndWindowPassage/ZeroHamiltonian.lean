module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.ExactWindow
public import JainFirst.StripBubble2Native
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Read the original cylindrical zero-Hamiltonian ends in complex source
coordinates, retaining the same target, perturbation, and physical traces. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer StripCompactness

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Iℝ²" => 𝓘(ℝ, R2)

/-- The literal translated continuation map in complex strip coordinates. -/
def shiftedComplexMap (u : ContinuationStrip D lower upper input output) (a : ℝ) : ℂ → M :=
  stripMap (compactStripShift a u.map) ∘ Complex.equivRealProdCLM

theorem shiftedComplexMap_smooth (u : ContinuationStrip D lower upper input output) (a : ℝ) :
    ContMDiffOn Iℂ I ∞ (shiftedComplexMap u a) complexStrip := by
  have hL : ContMDiff Iℂ Iℝ² ∞ Complex.equivRealProdCLM :=
    Complex.equivRealProdCLM.contDiff.contMDiff
  have hMap : MapsTo (fun z : ℂ ↦ Complex.equivRealProdCLM z) complexStrip closedStrip := by
    intro z hz
    exact hz
  change ContMDiffOn Iℂ I ∞ (stripMap (compactStripShift a u.map) ∘
    Complex.equivRealProdCLM) complexStrip
  exact (u.compactStripShift_smooth a).comp hL.contMDiffOn hMap

/-- For an exact zero-H endpoint window this is the homogeneous equation
in the actual target and original transverse-time family. -/
theorem shiftedComplexMap_zeroH_equation (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} (hD : D.ExactOnStripData P A) (a : ℝ)
    (hH : ∀ t y, P.hamiltonian (t, y) = 0)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) (ha : z.re + a ∈ A) :
    mfderiv Iℂ I (shiftedComplexMap u a) z Complex.I =
      (P.complexStructure.freezeSmooth z.im) (shiftedComplexMap u a z)
        (mfderiv Iℂ I (shiftedComplexMap u a) z (1 : ℂ)) := by
  let f := stripMap (compactStripShift a u.map)
  let L := Complex.equivRealProdCLM
  let q := L z
  have hq : q ∈ openStrip := hz
  have hqa : q.1 + a ∈ A := ha
  have heq := u.compactStripShift_equation_onEnd hD a q hq hqa
  have h := eq_neg_of_add_eq_zero_left heq
  have htime : stripTimeDerivative P (compactStripShift a u.map) q =
      P.complexStructure.tangentEndomorphism (q.2, f q) (mfderiv Iℝ² I f q (1, 0)) := by
    change stripTimeDerivative P (compactStripShift a u.map) q =
      P.complexStructure.tangentEndomorphism (q.2, stripMap (compactStripShift a u.map) q)
        (mfderiv Iℝ² I (stripMap (compactStripShift a u.map)) q (1, 0))
    rw [h, map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]
  have hzero : (fun y ↦ P.hamiltonian (q.2, y)) = fun _ ↦ 0 := funext (hH _)
  rw [stripTimeDerivative, hzero, SmoothTwoForm.hamiltonianVectorField_const,
    Pi.zero_apply, sub_zero] at htime
  have hf : MDifferentiableAt Iℝ² I f q :=
    ((u.compactStripShift_smooth a).contMDiffAt
      (mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
        (fun _ hw ↦ Ioo_subset_Icc_self hw))).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt Iℂ Iℝ² L z :=
    (L.contDiff.contMDiff : ContMDiff Iℂ Iℝ² ∞ L).mdifferentiableAt (by simp)
  have hread (w : ℂ) : mfderiv Iℂ I (shiftedComplexMap u a) z w =
      mfderiv Iℝ² I f q (L w) := by
    change mfderiv Iℂ I (f ∘ L) z w = _
    rw [mfderiv_comp z hf hL, mfderiv_eq_fderiv, L.fderiv]
    rfl
  rw [hread Complex.I, hread 1]
  change mfderiv Iℝ² I f q (0, 1) =
    (P.complexStructure.freezeSmooth q.2).toEndomorphism (f q) (mfderiv Iℝ² I f q (1, 0))
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact htime

/-- Literal traces on the two unchanged zero-H endpoint branes. -/
theorem shiftedComplexMap_at_lower (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} {K : Set M} (hL : ∀ s ∈ A, lower (stripParameter s) = K)
    (a : ℝ) {z : ℂ} (hz : z.im = 0) (ha : z.re + a ∈ A) :
    shiftedComplexMap u a z ∈ K :=
  shifted_at_lower u hL a (z := Complex.equivRealProdCLM z) hz ha

theorem shiftedComplexMap_at_upper (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} {K : Set M} (hL : ∀ s ∈ A, upper (stripParameter s) = K)
    (a : ℝ) {z : ℂ} (hz : z.im = 1) (ha : z.re + a ∈ A) :
    shiftedComplexMap u a z ∈ K :=
  shifted_at_upper u hL a (z := Complex.equivRealProdCLM z) hz ha

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_smooth

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_zeroH_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_zeroH_equation

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_at_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_at_lower

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_at_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shiftedComplexMap_at_upper
