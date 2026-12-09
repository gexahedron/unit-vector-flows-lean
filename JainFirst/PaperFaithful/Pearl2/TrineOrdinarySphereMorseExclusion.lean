module

public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.MorseCup
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-! The pure Morse configurations that could remain after a sphere takes the
entire Maslov-four budget. The flow legs throughout use the actual three
independent pullbacks of the trine field, including possible finite breaks. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "RP3" => ℙ ℝ (Fin 4 → ℝ)

variable (d : ProjectiveDiffeomorph)

private theorem point_injective : Function.Injective (cupInputPoint d) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg (manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) (cupInputFunction d)) hij
  simpa only [cupInputPoint_index] using h

/-- Read the entire actual stable cell in the chosen model coordinates. -/
theorem mem_stableSet_projective_iff (i : Fin 4) (q : TrineLevel) :
    q ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d i) ↔
      d (trineShearCoordinates q) ∈ rp3SymmetricField_adapted.flow.stableSet (coordinateLine i) := by
  rw [cupInput_stable_iff, Cup.inputField_stable_iff]

/-- Read the entire actual unstable cell in the same model coordinates. -/
theorem mem_unstableSet_projective_iff (i : Fin 4) (q : TrineLevel) :
    q ∈ (cupInputField_adapted d).flow.unstableSet (cupInputPoint d i) ↔
      d (trineShearCoordinates q) ∈ rp3SymmetricField_adapted.flow.unstableSet (coordinateLine i) := by
  have hphysical := preimage_unstable (cupInputField_adapted d) (Cup.inputField_adapted d)
    trineShearCoordinates (trineShearCoordinates.mfderiv_apply_mpullback (by simp)
      (Cup.inputField d)) (cupInputPoint d i)
  have hprojective := preimage_unstable (Cup.inputField_adapted d) rp3SymmetricField_adapted
    d (d.mfderiv_apply_mpullback (by simp) rp3SymmetricField) (d.symm (coordinateLine i))
  rw [← hphysical, mem_preimage, cupInputPoint, trineShearCoordinates.apply_symm_apply,
    ← hprojective, mem_preimage, d.apply_symm_apply]

theorem mem_stableSet_minimum_iff (q : TrineLevel) :
    q ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d 0) ↔
      d (trineShearCoordinates q) ∈ affineOpen (0 : Fin 4) := by
  rw [mem_stableSet_projective_iff, rp3SymmetricField_mem_stableSet_iff]
  simp

theorem point_mem_stableSet_minimum :
    cupInputPoint d 0 ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d 0) := by
  rw [mem_stableSet_minimum_iff, cupInputPoint, trineShearCoordinates.apply_symm_apply,
    d.apply_symm_apply]
  simp [coordinateLine]

theorem unstableSet_minimum :
    (cupInputField_adapted d).flow.unstableSet (cupInputPoint d 0) = {cupInputPoint d 0} := by
  apply (cupInputField_adapted d).unstableSet_eq_singleton_of_lt
  intro q hq
  change rp3Function (d (trineShearCoordinates (cupInputPoint d 0))) <
    rp3Function (d (trineShearCoordinates q))
  have hmin : d (trineShearCoordinates (cupInputPoint d 0)) = coordinateLine 0 := by
    rw [cupInputPoint, trineShearCoordinates.apply_symm_apply, d.apply_symm_apply]
  rw [hmin]
  exact rp3_strict_minimum _ fun he ↦ hq (trineShearCoordinates.injective
    (d.injective (he.trans hmin.symm)))

private theorem forward_end_eq_zero {q : TrineLevel} {i : Fin 4}
    (hq : q ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d 0))
    (a : ForwardEdge (cupInputField d) q (cupInputPoint d i)) : i = 0 :=
  point_injective d (tendsto_nhds_unique
    (a.flow_tendsto (cupInputField_adapted d) isPreconnected_Ici (Ici_mem_atTop 0))
    (Flow.mem_stableSet.1 hq))

private theorem backward_node_eq_minimum {q : TrineLevel}
    (a : BackwardEdge (cupInputField d) q (cupInputPoint d 0)) : q = cupInputPoint d 0 := by
  have hq := Flow.mem_unstableSet.2
    (a.flow_tendsto (cupInputField_adapted d) isPreconnected_Iic (Iic_mem_atBot 0))
  rwa [unstableSet_minimum, mem_singleton_iff] at hq

/-- A full gradient connection, presented by the two actual half-trajectories
at a common time-zero point. Its constant connections permit immediate breaks. -/
def Connection (i j : Fin 4) : Prop :=
  ∃ q : TrineLevel, Nonempty (BackwardEdge (cupInputField d) q (cupInputPoint d i)) ∧
    Nonempty (ForwardEdge (cupInputField d) q (cupInputPoint d j))

private theorem connection_from_minimum {i : Fin 4} (h : Connection d 0 i) : i = 0 := by
  obtain ⟨q, ⟨back⟩, ⟨forward⟩⟩ := h
  have hq := backward_node_eq_minimum d back
  subst q
  exact forward_end_eq_zero d (point_mem_stableSet_minimum d) forward

private theorem chain_from_minimum {i : Fin 4}
    (h : Relation.ReflTransGen (Connection d) 0 i) : i = 0 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih] at hstep
    exact connection_from_minimum d hstep

/-- The actual forward ray from a pure Morse node, followed by any finite
number of complete gradient connections in the same selected model. -/
def BrokenInput (q : TrineLevel) (i : Fin 4) : Prop :=
  ∃ j : Fin 4, Nonempty (ForwardEdge (cupInputField d) q (cupInputPoint d j)) ∧
    Relation.ReflTransGen (Connection d) j i

/-- The actual backward ray from a pure Morse node, allowing any finite
number of intervening breaks before the prescribed critical output. -/
def BrokenOutput (q : TrineLevel) (i : Fin 4) : Prop :=
  ∃ j : Fin 4, Relation.ReflTransGen (Connection d) i j ∧
    Nonempty (BackwardEdge (cupInputField d) q (cupInputPoint d j))

theorem brokenInput_end_eq_zero {q : TrineLevel} {i : Fin 4}
    (hq : q ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d 0))
    (h : BrokenInput d q i) : i = 0 := by
  obtain ⟨j, ⟨a⟩, hc⟩ := h
  have hj := forward_end_eq_zero d hq a
  subst j
  exact chain_from_minimum d hc

theorem brokenOutput_node_eq_minimum {q : TrineLevel} (h : BrokenOutput d q 0) :
    q = cupInputPoint d 0 := by
  obtain ⟨j, hc, ⟨a⟩⟩ := h
  have hj := chain_from_minimum d hc
  subst j
  exact backward_node_eq_minimum d a

/-- Every selected minimum belongs to every selected model's minimum basin.
This is a condition on the actual positions of the independently moved points. -/
def CommonMinimumBasins {A : Type*} (D : A → ProjectiveDiffeomorph) : Prop :=
  ∀ a b, D b ((D a).symm (coordinateLine 0)) ∈ affineOpen (0 : Fin 4)

/-- The sphere-only Maslov-four boundary candidate would have a constant
centre and three pure Morse legs at degrees `(1,2)→0`. Their exact flow
conditions are incompatible even with arbitrarily many breaks. -/
theorem no_brokenPureMorseY_of_commonMinimumBasins {A : Type*}
    (D : A → ProjectiveDiffeomorph) (hD : CommonMinimumBasins D) (a l r : A) :
    ¬ ∃ q : TrineLevel, BrokenOutput (D a) q 0 ∧
      BrokenInput (D l) q 1 ∧ BrokenInput (D r) q 2 := by
  rintro ⟨q, hOut, hLeft, _⟩
  have hq := brokenOutput_node_eq_minimum (D a) hOut
  subst q
  have hStable := (mem_stableSet_minimum_iff (D l) (cupInputPoint (D a) 0)).2 (by
    simpa only [cupInputPoint, trineShearCoordinates.apply_symm_apply] using hD a l)
  exact (by decide : (1 : Fin 4) ≠ 0) (brokenInput_end_eq_zero (D l) hStable hLeft)

/-- The common basin condition is simultaneous on any finite cohort of
independent nearby smooth models. Jointly continuous evaluation and inverse
evaluation suffice and allow the choices to satisfy additional open conditions. -/
theorem eventually_commonMinimumBasins {P A : Type*} [TopologicalSpace P] [Finite A]
    {p₀ : P} (D : P → A → ProjectiveDiffeomorph)
    (hD : ∀ a, Continuous fun q : P × RP3 ↦ D q.1 a q.2)
    (hInv : ∀ a, Continuous fun q : P × RP3 ↦ (D q.1 a).symm q.2)
    (h0 : ∀ a q, D p₀ a q = q) :
    ∀ᶠ p in 𝓝 p₀, CommonMinimumBasins (D p) := by
  refine eventually_all.2 fun a ↦ eventually_all.2 fun b ↦ ?_
  let q₀ : RP3 := coordinateLine 0
  have hInv0 : (D p₀ a).symm q₀ = q₀ := calc
    (D p₀ a).symm q₀ = (D p₀ a).symm (D p₀ a q₀) :=
      congrArg (fun q ↦ (D p₀ a).symm q) (h0 a q₀).symm
    _ = q₀ := (D p₀ a).symm_apply_apply q₀
  have hInvAt : ContinuousAt (fun p ↦ (D p a).symm q₀) p₀ :=
    ((hInv a).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hAt : ContinuousAt (fun p ↦ D p b ((D p a).symm q₀)) p₀ :=
    (hD b).continuousAt.comp (continuousAt_id.prodMk hInvAt)
  have hq₀ : q₀ ∈ affineOpen (0 : Fin 4) := by simp [q₀, coordinateLine]
  exact hAt.tendsto.eventually (by
    rw [hInv0, h0]
    exact (isOpen_affineOpen (0 : Fin 4)).mem_nhds hq₀)

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
