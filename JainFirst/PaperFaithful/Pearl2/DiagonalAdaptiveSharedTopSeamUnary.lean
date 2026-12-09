module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamGromov
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamGromov
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase

/-! The genuine unbroken top configurations on the far phase collars meet the physical neck seam. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryMorseBoundary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2550000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

def sharedTopExteriorFlag (upper : Bool) : Fin 2 := if upper then 1 else 0

theorem sharedTopExteriorFlag_order (upper : Bool) :
    sharedTopExteriorFlag upper = (nodeSlot (!upper)).rev := by
  cases upper <;> rfl

abbrev SharedSeamHead (upper : Bool) := (sharedTopBinaryY (sharedTopExteriorFlag upper)).node

def seamMovingMark (w : MinimumPhase) : TriangleSecondMark :=
  secondMark w.val w.property.1

private theorem seamOrbit_eq (q : TrineLevel) (i : Fin 3) (w : MinimumPhase) :
    Quotient.mk _ (sharedSeamMarkedDisc q i w) = (triangleTwoMarkedOrbit i q (seamMovingMark w)).val := by
  apply Quotient.sound
  exact ⟨DiscAutomorphism.refl, (normalizedDisc_eqOn_based i q).symm, fun _ ↦ rfl⟩

private theorem seamOrbit_out (q : TrineLevel) (i : Fin 3) (w : MinimumPhase) :
    DiscModuli.eval 1 (triangleTwoMarkedOrbit i q (seamMovingMark w)).val =
      basedBoundary i q w.val := by
  have h := secondEvaluation_eq_based i q (triangleTwoMarkedOrbit i q (seamMovingMark w))
  rwa [triangleTwoMarkedFibreEquiv_orbit] at h

/-- On each physical far collar the top unary data have the same exterior
input equation as the corresponding ordered binary cut. -/
structure SharedTopSeamUnary (i : Fin 3) (upper : Bool) where
  phase : MinimumPhase
  side : phaseSector phase = upper
  disc : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)
  markedDomain : triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 disc) ⟨disc, rfl⟩ = seamMovingMark phase
  input : SharedBinaryInputRay (sharedBinaryCoefficient (sharedTopExteriorFlag upper)) (DiscModuli.eval 0 disc) p₃
  output : BackwardEdge trineAdaptiveField (DiscModuli.eval 1 disc) p₃

private theorem input_eq {i : Fin 3} {upper : Bool} (u : SharedTopSeamUnary i upper) :
    DiscModuli.eval 0 u.disc = SharedSeamHead upper := by
  let m := sharedBinaryMove (sharedBinaryCoefficient (sharedTopExteriorFlag upper))
  have h := input_start_eq_top ((trineAdaptive_same_stable 3 _).1 u.input.original_stable)
  exact (m.apply_symm_apply _).symm.trans (congrArg m h)

private theorem disc_eq {i : Fin 3} {upper : Bool} (u : SharedTopSeamUnary i upper) :
    u.disc = (triangleTwoMarkedOrbit i (SharedSeamHead upper) (seamMovingMark u.phase)).val := by
  let q := SharedSeamHead upper
  have h : (⟨u.disc, input_eq u⟩ : TriangleTwoMarkedFibre i q) =
      triangleTwoMarkedOrbit i q (seamMovingMark u.phase) := by
    apply (triangleTwoMarkedFibreEquiv i q).injective
    rw [phaseAtBase, u.markedDomain, triangleTwoMarkedFibreEquiv_orbit]
  exact congrArg Subtype.val h

abbrev SharedTopSeamPhase (i : Fin 3) (upper : Bool) :=
  {w : MinimumPhase // phaseSector w = upper ∧ basedBoundary i (SharedSeamHead upper) w.val ∈ (Φ).unstableSet p₃}

def sharedTopSeamModel (i : Fin 3) (upper : Bool) (w : SharedTopSeamPhase i upper) :
    SharedTopSeamUnary i upper where
  phase := w.val
  side := w.property.1
  disc := (triangleTwoMarkedOrbit i (SharedSeamHead upper) (seamMovingMark w.val)).val
  markedDomain := (phaseAtBase _ _ (triangleTwoMarkedOrbit i (SharedSeamHead upper) (seamMovingMark w.val)).property).symm.trans
    (triangleTwoMarkedFibreEquiv_orbit _ _ _)
  input := by
    have h := (triangleTwoMarkedOrbit i (SharedSeamHead upper) (seamMovingMark w.val)).property
    rw [h]
    exact exterior_ray (sharedTopExteriorFlag upper)
  output := by
    rw [seamOrbit_out]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0) (Flow.mem_unstableSet.1 w.property.2)

private theorem seamUnary_ext {i : Fin 3} {upper : Bool} {u v : SharedTopSeamUnary i upper}
    (hphase : u.phase = v.phase) (hd : u.disc = v.disc) : u = v := by
  obtain ⟨w, h, d, hm, a, b⟩ := u
  obtain ⟨w', h', d', hm', a', b'⟩ := v
  change w = w' at hphase
  change d = d' at hd
  subst w'
  subst d'
  rw [SharedBinaryInputRay.eq_of_same_node a a',
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic b b']

/-- The far-collar phase is an exact inverse on the entire specified
actual two-marked quotient and ray carrier. -/
def sharedTopSeamUnaryEquiv (i : Fin 3) (upper : Bool) :
    SharedTopSeamUnary i upper ≃ SharedTopSeamPhase i upper where
  toFun u := ⟨u.phase, u.side, by
    have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
      isPreconnected_Iic u.output (Iic_mem_atBot 0))
    rw [disc_eq u, seamOrbit_out] at h
    exact h⟩
  invFun := sharedTopSeamModel i upper
  left_inv u := seamUnary_ext rfl (disc_eq u).symm
  right_inv _ := rfl

theorem sharedTopSeamModel_nativeDisc (i : Fin 3) (upper : Bool) (w : SharedTopSeamPhase i upper) :
    Quotient.mk _ (sharedSeamMarkedDisc (SharedSeamHead upper) i w.val) = (sharedTopSeamModel i upper w).disc :=
  seamOrbit_eq _ _ _

private theorem top_unstable_open : IsOpen ((Φ).unstableSet p₃) := by
  have e : (Φ).unstableSet p₃ = trineShearCoordinates ⁻¹' affineOpen (3 : Fin 4) := by
    ext q
    rw [trineAdaptive_same_unstable, TopUnary.trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff]
    have h : ∀ j : Fin 4, ¬ (3 : Fin 4) < j := by decide
    simp only [h, false_implies, implies_true, and_true, mem_preimage]
  rw [e]
  exact (isOpen_affineOpen _).preimage trineShearCoordinates.continuous

/-- Every approach in the indicated physical sign eventually lies in the
whole actual unbroken collar carrier for those fixed ordered equations. -/
theorem sharedTopSeamPhase_eventually (i : Fin 3) (upper : Bool) (w : ℕ → MinimumPhase)
    (hside : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (h : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    ∀ᶠ n in atTop, ∃ a : SharedTopSeamPhase i upper, a.val = w n := by
  let q := SharedSeamHead upper
  have hq : q ∈ (Φ).unstableSet p₃ := sharedBinaryRoot_top_unstable _
  have hc := ((continuous_basedBoundary i q).continuousAt (x := (1 : Circle))).tendsto.comp h
  rw [basedBoundary_one] at hc
  filter_upwards [hside, hc.eventually (top_unstable_open.mem_nhds hq)] with n hn hm
  exact ⟨⟨w n, hn, hm⟩, rfl⟩

theorem sharedTopSeamOutput_tendsto (i : Fin 3) (upper : Bool) (w : ℕ → MinimumPhase)
    (h : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    Tendsto (fun n ↦ adaptiveRay (Iic (0 : ℝ)) (basedBoundary i (SharedSeamHead upper) (w n).val)) atTop
      (𝓝 (adaptiveRay (Iic 0) (SharedSeamHead upper))) ∧
    ∀ t : Iic (0 : ℝ), adaptiveRay (Iic 0) (SharedSeamHead upper) t =
      (sharedTopBinaryY (sharedTopExteriorFlag upper)).output.curve t := by
  let q := SharedSeamHead upper
  have hc := ((continuous_basedBoundary i q).continuousAt (x := (1 : Circle))).tendsto.comp h
  rw [basedBoundary_one] at hc
  exact ⟨(adaptiveRay (Iic (0 : ℝ))).continuous.continuousAt.tendsto.comp hc, fun _ ↦ rfl⟩

/-- The two native marked approaches use the same normalized leaf as the
zero-length inserted edge on the corresponding ordered binary cut. -/
theorem sharedTopSeam_matches_neck (i : Fin 3) (upper : Bool) :
    (sharedSeamDisc (SharedSeamHead upper) i upper).tree.component 1 =
      .disc (sharedTopNeckLeaf (sharedTopExteriorFlag upper) i 0).map := by
  rw [sharedSeamDisc_leaf, sharedTopNeckLeaf_zero]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
