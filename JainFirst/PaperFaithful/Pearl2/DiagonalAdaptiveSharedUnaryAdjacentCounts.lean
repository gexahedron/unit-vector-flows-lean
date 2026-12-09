module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryWitnessTransport
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier

/-! An actual configuration inverse transfers each adjacent Maslov-two
class count to the shared stabilized unary equation. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection FirstUnaryStrings HighUnary MiddleUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 1600

private def unaryPhaseEquiv : ℝ ≃ TriangleSecondMark := Equiv.ofBijective sharedUnarySecondMark ⟨by
  intro s t h
  have he := congrArg (fun w : TriangleSecondMark ↦ (w.val : ℂ).im / (1 - (w.val : ℂ).re)) h
  change (sourcePhase s : ℂ).im / (1 - (sourcePhase s : ℂ).re) =
    (sourcePhase t : ℂ).im / (1 - (sourcePhase t : ℂ).re) at he
  rwa [phase_parameter_recover, phase_parameter_recover] at he, by
  intro w
  have hn : (w.val : Circle) ≠ 1 := by
    intro hw
    apply w.property
    exact Circle.ext ((congrArg (fun s : Circle ↦ (s : ℂ)) hw).trans FirstUnaryMorseBoundary.firstMark_value.symm)
  obtain ⟨s, hs⟩ := sourcePhase_exhaustive w.val hn
  exact ⟨s, Subtype.ext hs⟩⟩

private abbrev SingleClass (k z : Fin 4) (j : Fin 3) :=
  {u : RoundUnary.SingleFor trineAdaptiveField k z // u.disc.relClass = trineDiagonalBasis j}

private def outputFirstOrbit {j : Fin 3}
    (d : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis j)) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis j, swapOrbit d⟩, diagonal_ne_zero j⟩

private theorem outputFirst_eval {j : Fin 3}
    (d : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis j)) (m : Fin 2) :
    (outputFirstOrbit d).eval m = DiscModuli.eval (Fin.revPerm m) d := swapOrbit_eval d m

private def toSingle {k z : Fin 4} {j : Fin 3}
    (u : SharedUnaryConfiguration (fun _ ↦ 0) k z j) : SingleClass k z j :=
  ⟨⟨outputFirstOrbit u.disc,
    by rw [outputFirst_eval]; exact u.output,
    by rw [outputFirst_eval]; exact sharedBinaryZeroRayEquiv _ _ u.input⟩, rfl⟩

private def ofSingle {k z : Fin 4} {j : Fin 3} (u : SingleClass k z j) :
    SharedUnaryConfiguration (fun _ ↦ 0) k z j := by
  obtain ⟨⟨⟨⟨B, d⟩, hN⟩, out, inp⟩, hB⟩ := u
  change B = trineDiagonalBasis j at hB
  subst B
  let D := swapOrbit d
  let w := triangleTwoMarkedFibreEquiv j (DiscModuli.eval 0 D) ⟨D, rfl⟩
  let s := unaryPhaseEquiv.symm w
  have h0 : DiscModuli.eval 0 D = DiscModuli.eval 1 d := swapOrbit_eval d 0
  have h1 : DiscModuli.eval 1 D = DiscModuli.eval 0 d := swapOrbit_eval d 1
  refine ⟨s, D, (unaryPhaseEquiv.apply_symm_apply w).symm, ?_, ?_⟩
  · rw [h0]
    exact (sharedBinaryZeroRayEquiv _ _).symm inp
  · rw [h1]
    exact out

private def sharedUnaryZeroSingleEquiv (k z : Fin 4) (j : Fin 3) :
    SharedUnaryConfiguration (fun _ ↦ 0) k z j ≃ SingleClass k z j where
  toFun := toSingle
  invFun := ofSingle
  left_inv u := by
    have hd : (ofSingle (toSingle u)).disc = u.disc := swapOrbit_twice u.disc
    apply SharedUnaryConfiguration.ext_phase_disc _ hd
    have ha := (ofSingle (toSingle u)).markedDomain
    have hb := u.markedDomain
    apply unaryPhaseEquiv.injective
    change sharedUnarySecondMark (ofSingle (toSingle u)).phase = sharedUnarySecondMark u.phase
    rw [← ha, ← hb]
    exact congrArg (fun d : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis j) ↦
      triangleTwoMarkedFibreEquiv j (DiscModuli.eval 0 d) ⟨d, rfl⟩) hd
  right_inv u := by
    obtain ⟨⟨⟨⟨B, d⟩, hN⟩, out, inp⟩, hB⟩ := u
    change B = trineDiagonalBasis j at hB
    subst B
    apply Subtype.ext
    apply RoundUnary.singleFor_eq_of_disc trineAdaptiveField_adapted
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (swapOrbit_twice d))

private theorem rigidSingle_class {k z : Fin 4} (h : k.val = z.val + 1) (u : RigidFibre k z) :
    (rigidAdjacentToSingle k z h u).val.disc.relClass = u.2.val.relClass := by
  obtain ⟨b, rfl⟩ := (singleMaslovToRigid_bijective k z h).2 u
  unfold rigidAdjacentToSingle
  simp only [Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply, Equiv.subtypeEquiv_apply]
  exact String.singleEquiv_class b.val

/-- The actual shared source-dependent carrier is equivalent to the
already counted full positive rigid unary fibre in this integral class. -/
def sharedUnaryAdjacentCountEquiv (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R)
    (k z : Fin 4) (h : k.val = z.val + 1) (j : Fin 3) :
    SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j ≃
      {u : RigidFibre k z // u.2.val.relClass = trineDiagonalBasis j} := by
  let E := (rigidAdjacentToSingle k z h).subtypeEquiv
    (p := fun u ↦ u.2.val.relClass = trineDiagonalBasis j)
    (q := fun u ↦ u.val.disc.relClass = trineDiagonalBasis j)
    (fun u ↦ by rw [rigidSingle_class h u])
  let F : {u : {a : RoundUnary.SingleFor trineAdaptiveField k z // trineRelativeMaslov a.disc.relClass = 2} //
      u.val.disc.relClass = trineDiagonalBasis j} ≃ SingleClass k z j :=
    ⟨fun u ↦ ⟨u.val.val, u.property⟩,
      fun u ↦ ⟨⟨u.val, by rw [u.property, trineRelativeMaslov_diagonalBasis]⟩, u.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hz : z < k := by change z.val < k.val; omega
  exact (sharedUnaryAdjacentEquiv R hR k z j hz).trans ((sharedUnaryZeroSingleEquiv k z j).trans (F.symm.trans E.symm))

theorem sharedUnaryAdjacentCount (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R)
    (k z : Fin 4) (h : k.val = z.val + 1) (j : Fin 3) :
    Nat.card (SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j) =
      Nat.card {u : RigidFibre k z // u.2.val.relClass = trineDiagonalBasis j} :=
  Nat.card_congr (sharedUnaryAdjacentCountEquiv R hR k z h j)

/-- One, two, and one actual configurations per diagonal class for
the three adjacent positive rigid slots on the shared cutoff. -/
theorem sharedUnaryAdjacentCount_value (D : Family) (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R)
    (k z : Fin 4) (h : k.val = z.val + 1) (j : Fin 3) :
    Nat.card (SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j) =
      (if k = 2 then 2 else 1) := by
  have hu : k.val + 1 ≠ z.val := by omega
  let E := (positiveDescendingEquiv D k z hu).subtypeEquiv
    (p := fun a ↦ (withAdaptivePureUnary D).relClass 1 ![k] z a = trineDiagonalBasis j)
    (q := fun a ↦ (withAdaptiveUnary D).relClass 1 ![k] z a = trineDiagonalBasis j)
    (fun a ↦ by rw [positiveDescendingEquiv_class])
  have hE : Nat.card {u : RigidFibre k z // u.2.val.relClass = trineDiagonalBasis j} =
      actualUnaryClassTable k z (trineDiagonalBasis j) :=
    (Nat.card_congr E.symm).trans (class_card_actualUnaryClassTable D k z (trineDiagonalBasis j))
  rw [sharedUnaryAdjacentCount R hR k z h j, hE, actualUnaryClassTable,
    ite_eq_right hu, ite_eq_left h, ite_eq_left ⟨j, rfl⟩]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
