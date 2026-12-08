module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.RawFlow
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroHamiltonian
public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The compact endpoint in its actual moving Hamiltonian frame, using
canonical complex strip coordinates on each exact window. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form}

local notation "R2" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Iℝ²" => 𝓘(ℝ, R2)

def rawStraightenedComplex (P : StripData form) (m : C(ChordInterval × ChordInterval, M)) : ℂ → M :=
  rawStraightened P m ∘ Complex.equivRealProdCLM

omit [I.Boundaryless] in
theorem rawStraightenedComplex_smooth (hform : form.IsNondegenerate)
    (m : C(ChordInterval × ChordInterval, M))
    (hSmooth : ContMDiffOn Iℝ² I ∞ (stripMap m) closedStrip) :
    ContMDiffOn Iℂ I ∞ (rawStraightenedComplex P m) complexStrip := by
  have hL : ContMDiff Iℂ Iℝ² ∞ Complex.equivRealProdCLM :=
    Complex.equivRealProdCLM.contDiff.contMDiff
  have hm : MapsTo (fun z : ℂ ↦ Complex.equivRealProdCLM z) complexStrip closedStrip :=
    fun _ hz ↦ hz
  exact (rawStraightened_smooth hform m hSmooth).comp hL.contMDiffOn hm

theorem rawStraightenedComplex_equation (hform : form.IsSymplectic)
    (m : C(ChordInterval × ChordInterval, M))
    (hSmooth : ContMDiffOn Iℝ² I ∞ (stripMap m) closedStrip)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (heq : let q := Complex.equivRealProdCLM z
      mfderiv Iℝ² I (stripMap m) q (1, 0) +
        P.complexStructure.tangentEndomorphism (q.2, stripMap m q)
          (stripTimeDerivative P m q) = 0) :
    mfderiv Iℂ I (rawStraightenedComplex P m) z Complex.I =
      ((chordFlowStraightenedData P hform).complexStructure.freezeSmooth z.im)
        (rawStraightenedComplex P m z)
        (mfderiv Iℂ I (rawStraightenedComplex P m) z (1 : ℂ)) := by
  let D := chordFlowStraightenedData P hform
  let f := rawStraightened P m
  let L := Complex.equivRealProdCLM
  let q := L z
  have hq : q ∈ openStrip := hz
  have h := rawStraightened_equation hform.isNondegenerate m hSmooth hq heq
  have ht (a : TangentSpace I (f q)) :
      D.complexStructure.tangentEndomorphism (q.2, f q) a =
        chordFlowPulledStructure P hform.isNondegenerate (f q) q.2 a :=
    chordFlowPulledFamily_apply P hform.isNondegenerate q.2 (f q) a
  have he : mfderiv Iℝ² I f q (1, 0) + D.complexStructure.tangentEndomorphism
      (q.2, f q) (mfderiv Iℝ² I f q (0, 1)) = 0 := by
    rw [ht]
    exact h
  have htime : mfderiv Iℝ² I f q (0, 1) =
      D.complexStructure.tangentEndomorphism (q.2, f q) (mfderiv Iℝ² I f q (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left he, map_neg,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]
  have hf : MDifferentiableAt Iℝ² I f q :=
    ((rawStraightened_smooth hform.isNondegenerate m hSmooth).contMDiffAt
      (mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
        (fun _ hw ↦ Ioo_subset_Icc_self hw))).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt Iℂ Iℝ² L z :=
    (L.contDiff.contMDiff : ContMDiff Iℂ Iℝ² ∞ L).mdifferentiableAt (by simp)
  have hread (w : ℂ) : mfderiv Iℂ I (rawStraightenedComplex P m) z w =
      mfderiv Iℝ² I f q (L w) := by
    change mfderiv Iℂ I (f ∘ L) z w = _
    rw [mfderiv_comp z hf hL, mfderiv_eq_fderiv, L.fderiv]
    rfl
  rw [hread Complex.I, hread 1]
  change mfderiv Iℝ² I f q (0, 1) =
    (D.complexStructure.freezeSmooth q.2).toEndomorphism (f q) (mfderiv Iℝ² I f q (1, 0))
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact htime

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightenedComplex_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightenedComplex_equation
