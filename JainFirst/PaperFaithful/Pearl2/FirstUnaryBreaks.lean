module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-!
# Morse breaking at the first trine incidence

At the actual minimum the descending field cannot begin a nonconstant full
trajectory. An actual minimal disc attached there has its entire second
evaluation on an axial boundary. All these boundary points lie in the stable
strata of indices zero and one after the chosen shear. This excludes a
nonconstant descending trajectory from the end of the second ray to index one.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks

open FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false

private theorem stable_iff_projective (k : Fin 4) (p : TrineLevel) :
    p ∈ trineShearMorseField_adapted.flow.stableSet (trineShearMorsePoint k) ↔
      Incidence.shearDiffeomorph (projectiveTrineDiffeomorph.symm p) ∈
        rp3SymmetricField_adapted.flow.stableSet (coordinateLine k) := by
  have h := preimage_stable trineShearMorseField_adapted Incidence.shearField_adapted
    projectiveTrineDiffeomorph.symm
    (projectiveTrineDiffeomorph.symm.mfderiv_apply_mpullback (by simp) Incidence.shearField)
    (trineShearMorsePoint k)
  rw [← h]
  simpa only [trineShearMorsePoint, projectiveTrineDiffeomorph.symm_apply_apply, mem_preimage]
    using Incidence.shearField_stable_iff k (projectiveTrineDiffeomorph.symm p)

/-- Every actual axial boundary point misses the degree-two and degree-three stable sets. -/
theorem axialBoundary_not_mem_stable_high (i : Fin 3) (w : Circle) (k : Fin 4)
    (hk : 1 < k.val) : Incidence.axialBoundary i w ∉
      trineShearMorseField_adapted.flow.stableSet (trineShearMorsePoint k) := by
  intro h
  have hh := (rp3SymmetricField_mem_stableSet_iff _ _).1 ((stable_iff_projective k _).1 h)
  let p := projectiveTrineHomeomorph.symm (Incidence.axialBoundary i w)
  have h0 : Incidence.shearDiffeomorph p ∉ Projectivization.affineOpen 0 :=
    hh.2 0 (by omega)
  have h1 : Incidence.shearDiffeomorph p ∉ Projectivization.affineOpen 1 :=
    hh.2 1 (by omega)
  have hw : w = -1 := (Incidence.axialBoundary_not_mem_affineOpen_zero_iff i w).1
    (fun hp ↦ h0 ((Incidence.shear_mem_affineOpen_zero_iff p).2 hp))
  have hstable := (Incidence.axialBoundary_mem_shearStableOne_iff i w).2 hw
  exact h1 ((Incidence.shearStableOne_iff p).1 hstable).1

/-- The actual second evaluation of any minimum-attached Maslov-two disc cannot have a
forward ray to a critical point of index greater than one. -/
theorem marked_eval_limit_le_one {B : IntegralTrineRelativeSecondHomology} (u : TwoMarkedDisc B)
    (hμ : trineRelativeMaslov B = 2)
    (output : BackwardEdge trineShearMorseField (markedEval u 0) (trineShearMorsePoint 0))
    (k : Fin 4) (input : ForwardEdge trineShearMorseField (markedEval u 1) (trineShearMorsePoint k)) :
    k.val ≤ 1 := by
  by_contra hk
  have hm := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
    isPreconnected_Iic output (Iic_mem_atBot 0))
  rw [unstableSet_minimum, mem_singleton_iff, trineShearMorsePoint_zero] at hm
  have hs := Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
    isPreconnected_Ici input (Ici_mem_atTop 0))
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support u.map (u.class_eq.symm ▸ hμ)
  have hB := u.class_eq.symm.trans hi
  subst B
  let q : TriangleTwoMarkedFibre i Incidence.axialBasePoint := ⟨Quotient.mk _ u, hm⟩
  have hax : markedEval u 1 = Incidence.axialBoundary i
      (triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint q).val :=
    Incidence.triangleTwoMarked_secondEvaluation_eq_axial i q
  rw [hax] at hs
  exact axialBoundary_not_mem_stable_high i _ k (Nat.lt_of_not_ge hk) hs

private theorem critical_lt_of_trajectory {a b : Fin 4} (hab : a ≠ b)
    (c : CompleteTrajectory trineShearMorseField (trineShearMorsePoint a) (trineShearMorsePoint b)) :
    b.val < a.val := by
  have hp : trineShearMorsePoint a ≠ trineShearMorsePoint b := by
    intro h
    apply hab
    apply Fin.ext
    exact ((trineShearMorsePoint_index a).symm.trans
      ((congrArg (manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction) h).trans
        (trineShearMorsePoint_index b)))
  let q := CompleteTrajectory.equivConnectingPoints trineShearMorseField_adapted
    (trineShearMorsePoint a) (trineShearMorsePoint b) c
  have h := trineShearMorseField_adapted.mem_Ioo_of_mem_unstableSet_inter_stableSet hp q.property
  rw [trineShearMorsePoint_value, trineShearMorsePoint_value] at h
  exact_mod_cast h.1.trans h.2

private theorem trajectory_at_same_point_constant (a : Fin 4)
    (c : CompleteTrajectory trineShearMorseField (trineShearMorsePoint a) (trineShearMorsePoint a)) :
    ∀ t, c.curve t = trineShearMorsePoint a := by
  let q := CompleteTrajectory.equivConnectingPoints trineShearMorseField_adapted
    (trineShearMorsePoint a) (trineShearMorsePoint a) c
  have h0 : c.curve 0 = trineShearMorsePoint a :=
    trineShearMorseField_adapted.eq_of_mem_unstableSet_inter_stableSet q.property
  intro t
  rw [← trineShearMorseField_adapted.flow_apply_eq_of_isMIntegralCurve c.integralCurve t, h0]
  exact trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical a) t

/-- The minimum cannot be the start of a nonconstant complete segment in a broken ray. -/
theorem no_break_from_minimum (k : Fin 4)
    (c : CompleteTrajectory trineShearMorseField (trineShearMorsePoint 0) (trineShearMorsePoint k)) :
    k = 0 ∧ ∀ t, c.curve t = trineShearMorsePoint 0 := by
  have hk : k = 0 := by
    by_contra h
    have hv := critical_lt_of_trajectory (fun he ↦ h he.symm) c
    omega
  subst k
  exact ⟨rfl, trajectory_at_same_point_constant 0 c⟩

/-- A complete segment after the actual forward ray cannot give a nonconstant break
before index one in the first unary entry. -/
theorem no_break_to_one {B : IntegralTrineRelativeSecondHomology} (u : TwoMarkedDisc B)
    (hμ : trineRelativeMaslov B = 2)
    (output : BackwardEdge trineShearMorseField (markedEval u 0) (trineShearMorsePoint 0))
    (k : Fin 4) (input : ForwardEdge trineShearMorseField (markedEval u 1) (trineShearMorsePoint k))
    (c : CompleteTrajectory trineShearMorseField (trineShearMorsePoint k) (trineShearMorsePoint 1)) :
    k = 1 ∧ ∀ t, c.curve t = trineShearMorsePoint 1 := by
  have hle := marked_eval_limit_le_one u hμ output k input
  have hk : k = 1 := by
    by_contra h
    have hv := critical_lt_of_trajectory h c
    omega
  subst k
  exact ⟨rfl, trajectory_at_same_point_constant 1 c⟩

end JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
