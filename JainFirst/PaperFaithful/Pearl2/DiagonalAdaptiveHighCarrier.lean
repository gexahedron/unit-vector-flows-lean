module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighMatching
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily

/-! The exact high two-disc count on the single actual chosen unary datum. -/

public noncomputable section

open Filter Function Matrix Set TauCeti
open scoped BigOperators Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryCarrier FirstUnaryStrings HighUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

private theorem critical_ray (k : Fin 4) (s : Filter ℝ) :
    Tendsto (fun t : ℝ ↦ Φ t (trineShearMorsePoint k)) s (𝓝 (trineShearMorsePoint k)) :=
  tendsto_const_nhds.congr fun t ↦
    (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical k) t).symm

private def makeString {i j : Fin 3} (a : AdaptiveMatch i j) : String 3 0 1 where
  disc := ![lowerOrbit i a.lowerPhase, upperOrbit j a.upperPhase]
  duration _ := a.duration
  attachment k := by
    obtain rfl : k = 0 := Fin.eq_zero k
    change Φ a.duration.val ((lowerOrbit i a.lowerPhase).eval 1) = (upperOrbit j a.upperPhase).eval 0
    apply trineShearCoordinates.injective
    change trineShearCoordinates (Φ a.duration.val ((lowerOrbit i a.lowerPhase).eval 1)) =
      trineShearCoordinates ((upperOrbit j a.upperPhase).eval 0)
    rw [← trineAdaptiveFlow_coordinates, lowerOrbit_interior, upperOrbit_interior]
    exact a.attachment
  output := by
    change BackwardEdge trineAdaptiveField ((lowerOrbit i a.lowerPhase).eval 0) p₀
    rw [lowerOrbit_exterior]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0) (critical_ray 0 atBot)
  input := by
    change ForwardEdge trineAdaptiveField ((upperOrbit j a.upperPhase).eval 1) p₃
    rw [upperOrbit_exterior]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0) (critical_ray 3 atTop)

private theorem makeString_class {i j : Fin 3} (a : AdaptiveMatch i j) :
    (makeString a).relClass = trineDiagonalBasis i + trineDiagonalBasis j := by
  rw [String.relClass, Fin.sum_univ_two]
  change (lowerOrbit i a.lowerPhase).relClass + (upperOrbit j a.upperPhase).relClass = _
  rw [lowerOrbit_class, upperOrbit_class]

/-- Expected-dimension-zero source with exactly two actual discs, with
ordered marks, relative classes and all three actual flow edges. -/
abbrev HighTwoDisc := {a : String 3 0 1 // a.expectedDimension = 0}

private def makeRigid : (Σ i : Fin 3, Σ j : Fin 3, AdaptiveMatch i j) → HighTwoDisc
  | ⟨i, j, a⟩ => ⟨makeString a, by
      rw [String.expectedDimension_eq, makeString_class, map_add,
        trineRelativeMaslov_diagonalBasis, trineRelativeMaslov_diagonalBasis]
      norm_num⟩

private theorem makeRigid_injective : Injective makeRigid := by
  rintro ⟨i, j, a⟩ ⟨i', j', a'⟩ h
  have hL : lowerOrbit i a.lowerPhase = lowerOrbit i' a'.lowerPhase :=
    congrArg (fun q : HighTwoDisc ↦ q.val.disc 0) h
  have hU : upperOrbit j a.upperPhase = upperOrbit j' a'.upperPhase :=
    congrArg (fun q : HighTwoDisc ↦ q.val.disc 1) h
  have hT : a.duration = a'.duration := congrArg (fun q : HighTwoDisc ↦ q.val.duration 0) h
  have hi : i = i' := trineDiagonalBasis.injective (by
    simpa only [lowerOrbit_class] using congrArg MarkedOrbit.relClass hL)
  have hj : j = j' := trineDiagonalBasis.injective (by
    simpa only [upperOrbit_class] using congrArg MarkedOrbit.relClass hU)
  subst i'
  subst j'
  have hr := lowerOrbit_injective i hL
  have hs := upperOrbit_injective j hU
  cases a
  cases a'
  cases hr
  cases hs
  cases hT
  rfl

private theorem makeRigid_surjective : Surjective makeRigid := by
  intro a
  have hmin := (trineAdaptive_same_unstable 0 ((a.val.disc 0).eval 0)).1
    (Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
      isPreconnected_Iic a.val.output (Iic_mem_atBot 0)))
  have htop := (trineAdaptive_same_stable 3 ((a.val.disc 1).eval 1)).1
    (Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
      isPreconnected_Ici a.val.input (Ici_mem_atTop 0)))
  rw [unstableSet_minimum, mem_singleton_iff] at hmin
  obtain ⟨i, r, hL⟩ := lowerOrbit_exhaustive (a.val.disc 0) (two_disc_rigid_components a.val a.property 0) hmin
  obtain ⟨j, s, hU⟩ := upperOrbit_exhaustive (a.val.disc 1) (two_disc_rigid_components a.val a.property 1)
    (input_start_eq_top htop)
  have h := a.val.attachment 0
  change Φ (a.val.duration 0).val ((a.val.disc 0).eval 1) = (a.val.disc 1).eval 0 at h
  have hAttach : adaptiveFlow (a.val.duration 0).val (lowerPoint i r) = upperPoint j s := by
    rw [← lowerOrbit_interior, ← upperOrbit_interior, hL, hU,
      trineAdaptiveFlow_coordinates, h]
  let m : AdaptiveMatch i j := ⟨r, s, a.val.duration 0, hAttach⟩
  refine ⟨⟨i, j, m⟩, Subtype.ext ?_⟩
  apply String.eq_of_discs_durations
  · funext k
    fin_cases k
    · exact hL
    · exact hU
  · funext k
    obtain rfl : k = 0 := Fin.eq_zero k
    rfl

/-- The complete matched two-disc carrier, with the calculation retaining
both ordered relative classes, both actual marked maps and the actual time. -/
def highTwoDiscEquiv : (Σ i : Fin 3, Σ j : Fin 3, AdaptiveMatch i j) ≃ HighTwoDisc :=
  Equiv.ofBijective makeRigid ⟨makeRigid_injective, makeRigid_surjective⟩

theorem highTwoDiscEquiv_class (a : Σ i : Fin 3, Σ j : Fin 3, AdaptiveMatch i j) :
    (highTwoDiscEquiv a).val.relClass = trineDiagonalBasis a.1 + trineDiagonalBasis a.2.1 := by
  rcases a with ⟨i, j, a⟩
  exact makeString_class a

theorem highTwoDiscEquiv_geometry (i j : Fin 3) (a : AdaptiveMatch i j) :
    (highTwoDiscEquiv ⟨i, j, a⟩).val.disc 0 = lowerOrbit i a.lowerPhase ∧
    (highTwoDiscEquiv ⟨i, j, a⟩).val.disc 1 = upperOrbit j a.upperPhase ∧
    (highTwoDiscEquiv ⟨i, j, a⟩).val.duration 0 = a.duration := by
  simp [highTwoDiscEquiv, makeRigid, makeString]

theorem highTwoDisc_card : Nat.card HighTwoDisc = 3 :=
  (Nat.card_congr highTwoDiscEquiv.symm).trans all_adaptive_matches_card

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
