module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedPureTailRays
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryCup
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopUnaryFibre
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacentCounts
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! The corrected clock profile preserves the actual binary Y carriers
and every counted diagonal unary configuration, including their whole
physical rays in the unchanged rigid region. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection FirstUnaryMorseBoundary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3750000

local notation "p" k => trineShearMorsePoint k

def sharedClockGauge (a t : ℝ) : TrineLevel ≃ TrineLevel :=
  (sharedBinaryInputFamily a t).symm.trans (sharedPureTailFamily a t)

/-- The whole physical new ray is the explicit change of clock profile
on the earlier ray, including all intermediate times. -/
theorem SharedPureTailInputRay.oldEquiv_gauge {a : ℝ} {q p₀ : TrineLevel}
    (u : SharedPureTailInputRay a q p₀) (t : Ici (0 : ℝ)) :
    u.curve t = sharedClockGauge a t.val ((SharedPureTailInputRay.oldEquiv _ _ _ u).curve t) := by
  let v := SharedPureTailInputRay.oldEquiv _ _ _ u
  have hU := u.eqOn_flow t.property
  have hV := v.eqOn_flow t.property
  rw [extendCurve_apply _ _ t.property] at hU hV
  change u.curve t = sharedPureTailFamily a t.val ((sharedBinaryMove a).symm q) at hU
  change v.curve t = sharedBinaryInputFamily a t.val ((sharedBinaryMove a).symm q) at hV
  change u.curve t = sharedClockGauge a t.val (v.curve t)
  rw [hU, hV, sharedClockGauge, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The two ordered actual input rays use the fields that are pure on
both clock tails. -/
structure SharedPureTailY (x : Fin 2 → Fin 4) (z : Fin 4) where
  node : TrineLevel
  output : BackwardEdge trineAdaptiveField node (p z)
  input (j : Fin 2) : SharedPureTailInputRay (sharedBinaryCoefficient j) node (p (x j))

def sharedPureTailYEquiv (x : Fin 2 → Fin 4) (z : Fin 4) : SharedPureTailY x z ≃ SharedBinaryY x z where
  toFun u := ⟨u.node, u.output, fun j ↦ (SharedPureTailInputRay.oldEquiv _ _ _) (u.input j)⟩
  invFun u := ⟨u.node, u.output, fun j ↦ (SharedPureTailInputRay.oldEquiv _ _ _).symm (u.input j)⟩
  left_inv u := by
    obtain ⟨q, out, inp⟩ := u
    have h : (fun j ↦ (SharedPureTailInputRay.oldEquiv (sharedBinaryCoefficient j) q (p (x j))).symm
        ((SharedPureTailInputRay.oldEquiv _ _ _) (inp j))) = inp :=
      funext fun j ↦ (SharedPureTailInputRay.oldEquiv _ _ _).symm_apply_apply (inp j)
    exact congrArg (SharedPureTailY.mk q out) h
  right_inv u := by
    obtain ⟨q, out, inp⟩ := u
    have h : (fun j ↦ (SharedPureTailInputRay.oldEquiv (sharedBinaryCoefficient j) q (p (x j)))
        ((SharedPureTailInputRay.oldEquiv _ _ _).symm (inp j))) = inp :=
      funext fun j ↦ (SharedPureTailInputRay.oldEquiv _ _ _).apply_symm_apply (inp j)
    exact congrArg (SharedBinaryY.mk q out) h

theorem sharedPureTailYEquiv_node {x : Fin 2 → Fin 4} {z : Fin 4} (u : SharedPureTailY x z) :
    (sharedPureTailYEquiv x z u).node = u.node := by
  rw [sharedPureTailYEquiv]
  rfl

theorem sharedPureTailYEquiv_far {x : Fin 2 → Fin 4} {z : Fin 4} (u : SharedPureTailY x z)
    (j : Fin 2) (t : Ici (0 : ℝ)) (ht : 1 ≤ t.val) :
    ((sharedPureTailYEquiv x z u).input j).curve t = (u.input j).curve t :=
  SharedPureTailInputRay.oldEquiv_far (u.input j) t ht

theorem sharedPureTailY_cup_card (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Nat.card (SharedPureTailY ![i, j] z) = 1 :=
  (Nat.card_congr (sharedPureTailYEquiv _ _)).trans (sharedBinaryCupY_card i j z h)

/-- The diagonal source keeps the same honest marked quotient and phase
while using the time-compatible input equation. -/
structure SharedPureTailUnary (A : ℝ → ℝ) (k z : Fin 4) (i : Fin 3) where
  phase : ℝ
  disc : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)
  markedDomain : triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 disc) ⟨disc, rfl⟩ = sharedUnarySecondMark phase
  input : SharedPureTailInputRay (A phase) (DiscModuli.eval 0 disc) (p k)
  output : BackwardEdge trineAdaptiveField (DiscModuli.eval 1 disc) (p z)

def sharedPureTailUnaryEquiv (A : ℝ → ℝ) (k z : Fin 4) (i : Fin 3) :
    SharedPureTailUnary A k z i ≃ SharedUnaryConfiguration A k z i where
  toFun u := ⟨u.phase, u.disc, u.markedDomain, (SharedPureTailInputRay.oldEquiv _ _ _) u.input, u.output⟩
  invFun u := ⟨u.phase, u.disc, u.markedDomain, (SharedPureTailInputRay.oldEquiv _ _ _).symm u.input, u.output⟩
  left_inv u := by
    obtain ⟨s, d, hm, inp, out⟩ := u
    exact congrArg (fun u ↦ (⟨s, d, hm, u, out⟩ : SharedPureTailUnary A k z i))
      ((SharedPureTailInputRay.oldEquiv _ _ _).symm_apply_apply inp)
  right_inv u := by
    obtain ⟨s, d, hm, inp, out⟩ := u
    exact congrArg (fun u ↦ (⟨s, d, hm, u, out⟩ : SharedUnaryConfiguration A k z i))
      ((SharedPureTailInputRay.oldEquiv _ _ _).apply_symm_apply inp)

private theorem pureTailInput_eq_core {a : ℝ} {q p₀ : TrineLevel} (u : SharedPureTailInputRay a q p₀)
    (h : a = 0) : ((SharedPureTailInputRay.oldEquiv _ _ _) u).curve = u.curve := by
  subst a
  exact SharedPureTailInputRay.oldEquiv_zero_parameter u

/-- Every adjacent counted ray is literally the same function on the
whole forward half-line, since its marked phase lies in the zero region. -/
theorem sharedPureTailUnary_adjacent_curve (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R)
    (k z : Fin 4) (hz : z < k) (i : Fin 3) (u : SharedPureTailUnary (sharedUnarySourceParameter R) k z i) :
    ((sharedPureTailUnaryEquiv _ _ _ _ u).input).curve = u.input.curve := by
  let v := sharedPureTailUnaryEquiv _ _ _ _ u
  have h := (sharedUnaryRigidRadius_core R hR k z i hz).1 v
  exact pureTailInput_eq_core u.input (sharedUnarySourceParameter_core R u.phase h.le)

theorem sharedPureTailUnary_adjacent_card (D : Family) (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R)
    (k z : Fin 4) (h : k.val = z.val + 1) (i : Fin 3) :
    Nat.card (SharedPureTailUnary (sharedUnarySourceParameter R) k z i) = (if k = 2 then 2 else 1) :=
  (Nat.card_congr (sharedPureTailUnaryEquiv _ _ _ _)).trans (sharedUnaryAdjacentCount_value D R hR k z h i)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
