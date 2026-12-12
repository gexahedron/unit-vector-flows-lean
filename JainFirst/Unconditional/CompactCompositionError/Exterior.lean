module

public import JainFirst.Unconditional.CompactCompositionError.Splice
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-! Outside the middle window the full relative equation is exactly the corresponding translated comparison equation. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation

local notation "IS" => 𝓘(ℝ, Point)
variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (a b : C(Square, M))

private theorem nativeResidual_zero_of_shifted_germ
    {DH D : ContinuationData form} (U : C(Square, M))
    {lo up : ChordInterval → Set M} {i o : C(ChordInterval, M)}
    (u : ContinuationStrip D lo up i o)
    {z : Point} {a : ℝ} (hq : z + (a, 0) ∈ openStrip)
    (hg : stripMap U =ᶠ[𝓝 z] fun w : Point ↦ stripMap u.map (w + (a, 0)))
    (hH : (fun y : M ↦ DH.hamiltonian (z, y)) =
      (fun y : M ↦ D.hamiltonian (z + (a, 0), y)))
    (hJ : ∀ x : M, DH.complexStructure.tangentEndomorphism (z, x) =
      D.complexStructure.tangentEndomorphism (z + (a, 0), x)) :
    (continuationNativeResidual DH U z : E) = 0 := by
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hn : closedStrip ∈ 𝓝 (z + (a, 0)) :=
    mem_of_superset (hOpen.mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hu := (u.smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have ht : HasMFDerivAt IS IS (fun w : Point ↦ w + (a, 0)) z
      (ContinuousLinearMap.id ℝ Point) :=
    ((hasFDerivAt_id z).add_const (a, 0)).hasMFDerivAt
  have hx : stripMap U z = stripMap u.map (z + (a, 0)) := hg.eq_of_nhds
  have hd : (mfderiv IS I (stripMap U) z : Point →L[ℝ] E) =
      mfderiv IS I (stripMap u.map) (z + (a, 0)) := by
    rw [hg.mfderiv_eq (I := IS) (I' := I)]
    exact (hu.hasMFDerivAt.comp z ht).mfderiv.trans (ContinuousLinearMap.comp_id _)
  unfold continuationNativeResidual continuationTimeDerivative
  rw [hd, hx, hJ, hH]
  exact u.equation _ hq

theorem exterior_zero
    {F G D : ContinuationData form} {i o : C(ChordInterval, M)}
    (u : ContinuationStrip F (fun _ ↦ L₀) (fun _ ↦ L₁) γ o)
    (v : ContinuationStrip G (fun _ ↦ L₀) (fun _ ↦ L₁) i γ)
    {T : ℝ} (h : Good C u.map v.map T)
    {z : Point} (hz : z ∈ openStrip) (hw : 1 < |z.1|)
    (hleft : z.1 < -1 → AgreesAt D F z (z.1+T,z.2))
    (hright : 1 < z.1 → AgreesAt D G z (z.1-T,z.2)) :
    (continuationNativeResidual D (splice C u.map v.map T) z : E) = 0 := by
  have hn := (show IsOpen openStrip from isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  rcases lt_or_gt_of_ne (show z.1 ≠ -1 by intro e; rw [e,abs_neg,abs_one] at hw; exact lt_irrefl _ hw)
    with hl | hr
  · have eq : z + (T,0) = (z.1+T,z.2) := Prod.ext rfl (add_zero _)
    have hD : AgreesAt D F z (z + (T,0)) := eq.symm ▸ hleft hl
    have hq : z + (T,0) ∈ openStrip := by rw [eq]; exact hz
    refine nativeResidual_zero_of_shifted_germ _ u hq ?_ (funext hD.1) hD.2
    filter_upwards [hn, (isOpen_lt continuous_fst continuous_const).mem_nhds hl]
      with q hq hq'
    rw [h.read q (Ioo_subset_Icc_self hq),formula_left C _ _ (le_of_lt hq')]
  · have hpos : 1 < z.1 := by rcases lt_abs.mp hw with hx | hx <;> linarith
    have eq : z + (-T,0) = (z.1-T,z.2) := Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
    have hD : AgreesAt D G z (z + (-T,0)) := eq.symm ▸ hright hpos
    have hq : z + (-T,0) ∈ openStrip := by rw [eq]; exact hz
    refine nativeResidual_zero_of_shifted_germ _ v hq ?_ (funext hD.1) hD.2
    filter_upwards [hn, (isOpen_lt continuous_const continuous_fst).mem_nhds hpos]
      with q hq hq'
    rw [h.read q (Ioo_subset_Icc_self hq),formula_right C _ _ (le_of_lt hq')]
    simp only [sub_eq_add_neg,Prod.neg_mk,neg_zero]

end JainFirst.Unconditional.CompactCompositionError
