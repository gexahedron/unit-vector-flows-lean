module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
public import JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.Floer.Disc

/-!
# The actual top-to-two Maslov-two unary fibre

Normalize the input mark at the top point. Switching the ordered source
marks retains the entire disc map and class. Each diagonal circle then
has its computed unique output incidence and its actual two outer rays.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators Topology

namespace JainFirst.PaperFaithful.Pearl2.TopUnary

open RoundUnary FirstUnaryCarrier FirstUnaryStrings FirstUnaryMorseBoundary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₂" => trineShearMorsePoint (2 : Fin 4)

private abbrev Orbit (B : IntegralTrineRelativeSecondHomology) :=
  DiscModuli (L := triangle) triangleProductStructure 2 B

private def swapDisc {B : IntegralTrineRelativeSecondHomology} (u : TwoMarkedDisc B) :
    TwoMarkedDisc B :=
  ⟨u.map, u.class_eq, (Fin.revPerm (n := 2)).toEmbedding.trans u.mark⟩

private theorem swapDisc_twice {B : IntegralTrineRelativeSecondHomology} (u : TwoMarkedDisc B) :
    swapDisc (swapDisc u) = u := by
  obtain ⟨f, hf, m⟩ := u
  have h : (Fin.revPerm (n := 2)).toEmbedding.trans
      ((Fin.revPerm (n := 2)).toEmbedding.trans m) = m := by
    ext j
    fin_cases j <;> rfl
  exact congrArg (fun m' ↦ (⟨f, hf, m'⟩ : TwoMarkedDisc B)) h

private def swapOrbit {B : IntegralTrineRelativeSecondHomology} : Orbit B → Orbit B :=
  Quotient.map swapDisc (fun _ _ h ↦ by
    obtain ⟨g, hMap, hMark⟩ := h
    exact ⟨g, hMap, fun j ↦ hMark (Fin.revPerm j)⟩)

private theorem swapOrbit_eval {B : IntegralTrineRelativeSecondHomology} (a : Orbit B) (j : Fin 2) :
    DiscModuli.eval j (swapOrbit a) = DiscModuli.eval (Fin.revPerm j) a := by
  refine Quotient.inductionOn a ?_
  intro d
  rfl

private theorem swapOrbit_twice {B : IntegralTrineRelativeSecondHomology} (a : Orbit B) :
    swapOrbit (swapOrbit a) = a := by
  refine Quotient.inductionOn a ?_
  intro u
  change Quotient.mk _ (swapDisc (swapDisc u)) = Quotient.mk _ u
  rw [swapDisc_twice]

private theorem diagonal_ne_zero (i : Fin 3) : trineDiagonalBasis i ≠ 0 := by
  intro h
  have hμ := trineRelativeMaslov_diagonalBasis i
  rw [h, map_zero] at hμ
  norm_num at hμ

private def topMarkedOrbit (i : Fin 3) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis i,
    swapOrbit (triangleTwoMarkedOrbit i p₃ (secondMark (topPhase i) (topPhase_ne_one i))).val⟩,
    diagonal_ne_zero i⟩

private theorem topMarkedOrbit_eval_input (i : Fin 3) : (topMarkedOrbit i).eval 1 = p₃ := by
  let q := triangleTwoMarkedOrbit i p₃ (secondMark (topPhase i) (topPhase_ne_one i))
  change DiscModuli.eval 1 (swapOrbit q.val) = p₃
  rw [swapOrbit_eval]
  exact q.property

private theorem topMarkedOrbit_eval_output (i : Fin 3) :
    (topMarkedOrbit i).eval 0 = topBoundary i (topPhase i) := by
  let q := triangleTwoMarkedOrbit i p₃ (secondMark (topPhase i) (topPhase_ne_one i))
  change DiscModuli.eval 0 (swapOrbit q.val) = _
  rw [swapOrbit_eval]
  change DiscModuli.eval 1 q.val = _
  rw [secondEvaluation_eq_based]
  dsimp only [q]
  rw [triangleTwoMarkedFibreEquiv_orbit]
  rfl

private theorem topMarkedOrbit_exhaustive (a : MarkedOrbit)
    (hμ : trineRelativeMaslov a.relClass = 2)
    (hinput : a.eval 1 = p₃) (houtput : a.eval 0 ∈ (Φ).unstableSet p₂) :
    ∃ i : Fin 3, topMarkedOrbit i = a := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support a.representative.map
    (a.representative.class_eq.symm ▸ hμ)
  have hB : a.relClass = trineDiagonalBasis i := a.representative.class_eq.symm.trans hi
  obtain ⟨⟨B, q⟩, hne⟩ := a
  change B = trineDiagonalBasis i at hB
  subst B
  let v : TriangleTwoMarkedFibre i p₃ := ⟨swapOrbit q, by
    rw [swapOrbit_eval]
    exact hinput⟩
  let w := triangleTwoMarkedFibreEquiv i p₃ v
  have hEval : DiscModuli.eval 0 q = topBoundary i w.val := by
    have h := secondEvaluation_eq_based i p₃ v
    change DiscModuli.eval 1 (swapOrbit q) = _ at h
    rw [swapOrbit_eval] at h
    exact h
  change DiscModuli.eval 0 q ∈ (Φ).unstableSet p₂ at houtput
  rw [hEval] at houtput
  have hw := (topPhase_unstable_iff i w.val).1 houtput
  have hv : v = triangleTwoMarkedOrbit i p₃ (secondMark (topPhase i) (topPhase_ne_one i)) := by
    apply (triangleTwoMarkedFibreEquiv i p₃).injective
    rw [triangleTwoMarkedFibreEquiv_orbit]
    exact Subtype.ext hw
  have hq : swapOrbit q =
      (triangleTwoMarkedOrbit i p₃ (secondMark (topPhase i) (topPhase_ne_one i))).val :=
    congrArg Subtype.val hv
  refine ⟨i, ?_⟩
  apply Subtype.ext
  apply congrArg (Sigma.mk (trineDiagonalBasis i))
  rw [← hq, swapOrbit_twice]

private theorem stable_top : p₃ ∈ (Φ).stableSet p₃ := by
  apply Flow.mem_stableSet.2
  exact tendsto_const_nhds.congr (fun t ↦
    (trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 3) t).symm)

private def topString (i : Fin 3) : RoundUnary.String 3 2 0 where
  disc _ := topMarkedOrbit i
  duration := Fin.elim0
  attachment j := Fin.elim0 j
  output := HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (by
      rw [topMarkedOrbit_eval_output]
      exact (topPhase_unstable_iff i (topPhase i)).2 rfl))
  input := HalfTrajectory.ofFlow trineShearMorseField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((topMarkedOrbit_eval_input i).symm ▸ stable_top))

private theorem topString_class (i : Fin 3) : (topString i).relClass = trineDiagonalBasis i := by
  unfold RoundUnary.String.relClass
  rw [Fin.sum_univ_one]
  rfl

/-- The three explicit actual top-input rigid representatives. -/
def rigidTop (i : Fin 3) : RigidFibre 3 2 :=
  ⟨0, topString i, by rw [RoundUnary.String.expectedDimension_eq, topString_class,
    trineRelativeMaslov_diagonalBasis]; decide⟩

private theorem string_eq_of_disc_duration {i z : Fin 4} {n : ℕ}
    (a b : RoundUnary.String i z n) (hd : a.disc = b.disc) (ht : a.duration = b.duration) :
    a = b := by
  obtain ⟨ad, atime, ha, ao, ai⟩ := a
  obtain ⟨bd, btime, hb, bo, bi⟩ := b
  change ad = bd at hd
  change atime = btime at ht
  subst bd
  subst btime
  rw [HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Iic ao bo,
    HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Ici ai bi]

private theorem rigidTop_surjective : Surjective rigidTop := by
  rintro ⟨n, a, ha⟩
  have hμ : trineRelativeMaslov a.relClass = 2 := by
    rw [RoundUnary.String.expectedDimension_eq] at ha
    change (2 : ℤ) + trineRelativeMaslov a.relClass - 3 - 1 = 0 at ha
    linarith only [ha]
  have hn := a.internal_count_eq_zero hμ
  subst n
  have hClass : trineRelativeMaslov (a.disc 0).relClass = 2 := by
    change trineRelativeMaslov (∑ j : Fin 1, (a.disc j).relClass) = 2 at hμ
    rwa [Fin.sum_univ_one] at hμ
  have hinStable : (a.disc 0).eval 1 ∈ (Φ).stableSet p₃ :=
    Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Ici a.input (Ici_mem_atTop 0))
  have hout : (a.disc 0).eval 0 ∈ (Φ).unstableSet p₂ :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic a.output (Iic_mem_atBot 0))
  obtain ⟨i, hi⟩ := topMarkedOrbit_exhaustive (a.disc 0) hClass (input_start_eq_top hinStable) hout
  refine ⟨i, ?_⟩
  have hd : (topString i).disc = a.disc := funext fun j ↦ by
    change Fin 1 at j
    rw [Fin.eq_zero j]
    exact hi
  have ht : (topString i).duration = a.duration := funext fun j ↦ j.elim0
  exact congrArg (Sigma.mk 0) (Subtype.ext (string_eq_of_disc_duration _ _ hd ht))

/-- The entire actual top-to-two rigid positive unary carrier has
one element in each integral diagonal class. -/
def rigidTopEquiv : Fin 3 ≃ RigidFibre 3 2 := Equiv.ofBijective rigidTop ⟨by
  intro i j h
  have he := congrArg (fun a : RigidFibre 3 2 ↦ a.2.val.relClass) h
  change (topString i).relClass = (topString j).relClass at he
  exact trineDiagonalBasis.injective ((topString_class i).symm.trans (he.trans (topString_class j))),
  rigidTop_surjective⟩

theorem rigidTopEquiv_class (i : Fin 3) : (rigidTopEquiv i).2.val.relClass = trineDiagonalBasis i :=
  topString_class i

theorem rigidTop_card : Nat.card (RigidFibre 3 2) = 3 :=
  (Nat.card_congr rigidTopEquiv.symm).trans (by simp)

end JainFirst.PaperFaithful.Pearl2.TopUnary
