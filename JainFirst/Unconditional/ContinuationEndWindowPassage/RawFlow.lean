module

public import JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Local Hamiltonian straightening for a compact endpoint, using the
actual complete Hamiltonian chord flow, without assuming global ordinary
endpoints or a globally autonomous equation for the map. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} (hform : form.IsNondegenerate)
  (m : C(ChordInterval × ChordInterval, M))

include hform

/-- The literal translated map in the endpoint's moving Hamiltonian frame. -/
def rawStraightened (P : StripData form) (m : C(ChordInterval × ChordInterval, M)) :
    ℝ × ℝ → M :=
  fun z ↦ chordFlow P z.2 0 (stripMap m z)

theorem rawStraightened_recover (z : ℝ × ℝ) :
    chordFlow P 0 z.2 (rawStraightened P m z) = stripMap m z := by
  simp only [rawStraightened, chordFlow_trans P hform, chordFlow_self]

theorem rawStraightened_smooth
    (hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap m) closedStrip) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (rawStraightened P m) closedStrip := by
  have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  exact (chordFlow_contMDiff P hform).comp_contMDiffOn
    ((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn.prodMk hSmooth)

variable (hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap m) closedStrip)
include hSmooth

/-- The forward time map transports the ordinary two strip derivatives to the
Hamiltonian-perturbed derivatives of the original native strip. -/
theorem rawStraightened_derivatives {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    let v := rawStraightened P m
    let e := chordFlowTangentTransport P hform (v z) z.2
    (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap m) z (1, 0) ∧
    (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) : E) = stripTimeDerivative P m z := by
  let v := rawStraightened P m
  let w := fun x : ℝ × ℝ ↦ chordFlow P 0 x.2 (v x)
  have hnhds : openStrip ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  have hw : w =ᶠ[𝓝 z] stripMap m :=
    Eventually.of_forall (rawStraightened_recover hform m)
  have hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v z :=
    ((rawStraightened_smooth hform m hSmooth).mdifferentiableOn (by simp)).mdifferentiableAt
      (mem_of_superset hnhds (fun _ hx ↦ Ioo_subset_Icc_self hx))
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd z
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp (chordVectorField_complete P hform)
    ((chordVectorField_smooth P hform).of_le (by simp)) hτ hv.hasMFDerivAt 0).mfderiv
  have hDz (a : TangentSpace 𝓘(ℝ, ℝ × ℝ) z) :
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap m) z a : E) =
        (mfderiv I I (chordFlow P 0 z.2) (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z a) : E) +
          (show ℝ × ℝ from a).2 • (chordVectorField P z.2 (w z) : E) := by
    have hW : (mfderiv 𝓘(ℝ, ℝ × ℝ) I w z a : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap m) z a :=
      DFunLike.congr_fun (hw.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)) a
    exact hW.symm.trans (DFunLike.congr_fun hD a)
  have hf (a : ℝ × ℝ) :
      (chordFlowTangentTransport P hform (v z) z.2
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z a) : E) =
      (mfderiv I I (chordFlow P 0 z.2) (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z a) : E) :=
    chordFlowTangentTransport_apply P hform (v z) z.2 _
  constructor
  · rw [hf]
    change (mfderiv I I (chordFlow P 0 z.2) (v z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)) : E) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap m) z (1, 0) : E)
    simpa only [zero_smul, add_zero] using (hDz (1, 0)).symm
  · rw [hf]
    have ht := hDz (0, 1)
    have hx : (chordVectorField P z.2 (w z) : E) =
        chordVectorField P z.2 (stripMap m z) :=
      congrArg (fun x ↦ (chordVectorField P z.2 x : E)) hw.eq_of_nhds
    change _ = (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap m) z (0, 1) : E) -
      (chordVectorField P z.2 (stripMap m z) : E)
    rw [ht, hx]
    change (_ : E) = _ + (1 : ℝ) • _ - _
    rw [one_smul, add_sub_cancel_right]

/-- The original Hamiltonian flow removes the Hamiltonian on the exact window. -/
theorem rawStraightened_equation {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (heq : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap m) z (1, 0) +
      P.complexStructure.tangentEndomorphism (z.2, stripMap m z)
        (stripTimeDerivative P m z) = 0) :
    let v := rawStraightened P m
    Add.add (α := E) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))
      (chordFlowPulledStructure P hform (v z) z.2 (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1))) = 0 := by
  let v := rawStraightened P m
  let e := chordFlowTangentTransport P hform (v z) z.2
  have hbase : chordFlow P 0 z.2 (v z) = stripMap m z := rawStraightened_recover hform m z
  obtain ⟨h₁, h₂⟩ := rawStraightened_derivatives hform m hSmooth hz
  apply e.injective
  change (e ((mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0) : TangentSpace I (v z)) +
    (e.symm (P.complexStructure.tangentEndomorphism (z.2, chordFlow P 0 z.2 (v z))
      (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)))) : TangentSpace I (v z))) : E) = e 0
  rw [map_add, map_zero, e.apply_symm_apply]
  change (_ : E) + _ = 0
  change (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)) : E) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap m) z (1, 0) at h₁
  change (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) : E) = stripTimeDerivative P m z at h₂
  rw [h₁, h₂]
  have hJ := congrArg (fun x ↦ (P.complexStructure.tangentEndomorphism (z.2, x)
    (stripTimeDerivative P m z) : E)) hbase
  rw [hJ]
  exact heq

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_recover

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_smooth

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_derivatives

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.rawStraightened_equation
