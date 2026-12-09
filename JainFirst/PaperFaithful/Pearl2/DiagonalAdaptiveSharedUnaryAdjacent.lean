module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryCutoff
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryZeroRay
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! The closed collars support the actual change of coefficients while all
rigid adjacent marked discs and both physical rays are preserved. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary MiddleUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 1200

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k

/-- The actual smooth marked-disc orbit retains the second mark after the
interior diagonal point and the input mark are normalized. -/
def sharedUnarySecondMark (s : ℝ) : TriangleSecondMark :=
  secondMark (sourcePhase s) (sourcePhase_ne_one s)

/-- These are the full one-disc solutions in the indicated diagonal class
for the stabilized source-dependent half-ray equation. -/
structure SharedUnaryConfiguration (A : ℝ → ℝ) (k z : Fin 4) (j : Fin 3) where
  phase : ℝ
  disc : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis j)
  markedDomain : triangleTwoMarkedFibreEquiv j (DiscModuli.eval 0 disc) ⟨disc, rfl⟩ = sharedUnarySecondMark phase
  input : SharedBinaryInputRay (A phase) (DiscModuli.eval 0 disc) (p k)
  output : BackwardEdge trineAdaptiveField (DiscModuli.eval 1 disc) (p z)

namespace SharedUnaryConfiguration

variable {A B : ℝ → ℝ} {k z : Fin 4} {j : Fin 3}

theorem eval_output (u : SharedUnaryConfiguration A k z j) :
    DiscModuli.eval 1 u.disc = basedBoundary j (DiscModuli.eval 0 u.disc) (sourcePhase u.phase) := by
  have he := secondEvaluation_eq_based j (DiscModuli.eval 0 u.disc) ⟨u.disc, rfl⟩
  rw [u.markedDomain] at he
  exact he

theorem output_unstable (u : SharedUnaryConfiguration A k z j) :
    basedBoundary j (DiscModuli.eval 0 u.disc) (sourcePhase u.phase) ∈ (Φ).unstableSet (p z) := by
  have he := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
    isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rwa [u.eval_output] at he

/-- The only change of presentation transports the very same ray along
an equality of the coefficients at the marked source. -/
def changeCoefficient (u : SharedUnaryConfiguration A k z j) (h : A u.phase = B u.phase) :
    SharedUnaryConfiguration B k z j :=
  ⟨u.phase, u.disc, u.markedDomain, h ▸ u.input, u.output⟩

private theorem ext_phase_disc {u v : SharedUnaryConfiguration A k z j}
    (hs : u.phase = v.phase) (hd : u.disc = v.disc) : u = v := by
  obtain ⟨r, d, hm, hi, ho⟩ := u
  obtain ⟨s, d', hm', hi', ho'⟩ := v
  change r = s at hs
  change d = d' at hd
  subst s
  subst d'
  rw [SharedBinaryInputRay.eq_of_same_node hi hi',
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic ho ho']

end SharedUnaryConfiguration

/-- The universal empty collar radius can be chosen before all labels and
all diagonal classes. Every actual rigid adjacent solution for either
equation then lies where the two entire input fields coincide. -/
theorem exists_sharedUnaryRigidPreservation :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (k z : Fin 4) (j : Fin 3), z < k →
        (∀ u : SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j, |u.phase| < R) ∧
        (∀ u : SharedUnaryConfiguration (fun _ ↦ 0) k z j, |u.phase| < R) := by
  obtain ⟨R₀, hR₀, hExc⟩ := exists_sharedUnaryCutoff
  refine ⟨R₀, hR₀, fun R hR k z j hz ↦ ⟨?_, ?_⟩⟩
  · intro u
    by_contra! h
    exact hExc j k z hz _ _ _ (sharedUnarySourceParameter_mem R u.phase) (hR.trans h)
      u.input.original_stable u.output_unstable
  · intro u
    by_contra! h
    exact hExc j k z hz _ _ _ (by norm_num) (hR.trans h) u.input.original_stable u.output_unstable

def sharedUnaryRigidRadius : ℝ := Classical.choose exists_sharedUnaryRigidPreservation

theorem sharedUnaryRigidRadius_pos : 0 < sharedUnaryRigidRadius :=
  (Classical.choose_spec exists_sharedUnaryRigidPreservation).1

private theorem sharedUnaryRigidRadius_core (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R)
    (k z : Fin 4) (j : Fin 3) (h : z < k) :
    (∀ u : SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j, |u.phase| < R) ∧
    (∀ u : SharedUnaryConfiguration (fun _ ↦ 0) k z j, |u.phase| < R) :=
  (Classical.choose_spec exists_sharedUnaryRigidPreservation).2 R hR k z j h

/-- Actual configurations are preserved in their full class, using the
same marked quotient and the same physical paths on the entire rays. -/
def sharedUnaryAdjacentEquiv (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R) (k z : Fin 4) (j : Fin 3) (h : z < k) :
    SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j ≃
      SharedUnaryConfiguration (fun _ ↦ 0) k z j where
  toFun u := u.changeCoefficient
    (sharedUnarySourceParameter_core _ _ ((sharedUnaryRigidRadius_core R hR k z j h).1 u).le)
  invFun u := u.changeCoefficient
    (sharedUnarySourceParameter_core _ _ ((sharedUnaryRigidRadius_core R hR k z j h).2 u).le).symm
  left_inv _ := SharedUnaryConfiguration.ext_phase_disc rfl rfl
  right_inv _ := SharedUnaryConfiguration.ext_phase_disc rfl rfl

theorem sharedUnaryAdjacentEquiv_disc (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R) (k z : Fin 4)
    (j : Fin 3) (h : z < k) (u : SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j) :
    (sharedUnaryAdjacentEquiv R hR k z j h u).disc = u.disc := by
  rw [sharedUnaryAdjacentEquiv]
  rfl

private theorem cast_ray_curve {a b : ℝ} {q l : TrineLevel} (h : a = b)
    (u : SharedBinaryInputRay a q l) : (h ▸ u : SharedBinaryInputRay b q l).curve = u.curve := by
  subst b
  rfl

theorem sharedUnaryAdjacentEquiv_ray (R : ℝ) (hR : sharedUnaryRigidRadius ≤ R) (k z : Fin 4)
    (j : Fin 3) (h : z < k) (u : SharedUnaryConfiguration (sharedUnarySourceParameter R) k z j) :
    (sharedUnaryAdjacentEquiv R hR k z j h u).input.curve = u.input.curve := by
  change (u.changeCoefficient _).input.curve = u.input.curve
  exact cast_ray_curve _ u.input

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
