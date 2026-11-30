module

public import JainFirst.PaperFaithful.Pearl2.CliffordIncidence
public import JainFirst.PaperFaithful.Pearl2.CliffordSupport
public import JainFirst.PaperFaithful.Pearl2.CliffordCircle
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import TauCeti.Dynamics.Flow.Lyapunov
import all JainFirst.PaperFaithful.Pearl2.CliffordIncidence
import all JainFirst.PaperFaithful.Pearl2.CliffordSupport
import all Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Actual Clifford Morse cells and finite gradient/disc traces

The circle is the unit sphere in the real inner-product space `ℂ`. The height
function has exactly its two poles as critical points. Every adapted pseudo-gradient
is Morse--Smale, has zero mod-two Morse boundary, and has exactly the four cells used
in `CliffordIncidence`.

We also prove untouched-coordinate monotonicity for finite traces composed of actual
flow segments, actual stable/unstable half-trajectories, and the boundary values of
the supplied actual holomorphic discs. This makes the remaining native condition an
explicit trace realization, rather than an unexplained numerical monotonicity claim.
No native pearl carrier is constructed by the finite relation below.
-/

public noncomputable section

open Metric Set TauCeti
open JainFirst.EquatorTorusDisc
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] cliffordCircleFinrankFact cliffordCircleCharts
  cliffordCircleManifold

variable {n : ℕ} (maximum : Circle)
  {A : (p : Circle) → TangentSpace (𝓡 1) p}
  (hA : IsAdaptedPseudoGradient (M := Circle) (sphereHeight maximum) A)

/-- CE04, construction-existence; AD08, adaptation. The actual circle height function
has an adapted smooth pseudo-gradient; this is a proved existence statement. -/
theorem exists_circleHeight_adapted :
    ∃ A : (p : Circle) → TangentSpace (𝓡 1) p,
      IsAdaptedPseudoGradient (M := Circle) (sphereHeight maximum) A :=
  (isMorse_sphereHeight (n := 1) maximum).exists_isAdaptedPseudoGradient

/-- AD08, adaptation. The two actual height poles are distinct circle points. -/
theorem circleHeight_poles_ne : maximum ≠ -maximum :=
  ne_neg_of_mem_unit_sphere ℝ maximum

/-- AD08, adaptation. The displayed Clifford input product cells are precisely the
actual stable cells of the chosen circle height pseudo-gradient. -/
theorem cliffordInputCell_iff_stable (S : Finset (Fin n)) (p : Fin n → Circle) :
    CliffordInputCell maximum S p ↔
      ∀ j, p j ∈ hA.flow.stableSet (cliffordCriticalPoint maximum (-maximum) S j) := by
  constructor
  · intro h j
    by_cases hj : j ∈ S
    · simpa [cliffordCriticalPoint, hj, hA.stableSet_sphereHeight_self]
        using (show p j = maximum by simpa [CliffordInputCell, hj] using h j)
    · simpa [cliffordCriticalPoint, hj, hA.stableSet_sphereHeight_neg]
        using (show p j ≠ maximum by simpa [CliffordInputCell, hj] using h j)
  · intro h j
    by_cases hj : j ∈ S
    · simpa [CliffordInputCell, cliffordCriticalPoint, hj, hA.stableSet_sphereHeight_self]
        using h j
    · simpa [CliffordInputCell, cliffordCriticalPoint, hj, hA.stableSet_sphereHeight_neg]
        using h j

/-- AD08, adaptation. The displayed Clifford output product cells are precisely the
actual unstable cells of the chosen circle height pseudo-gradient. -/
theorem cliffordOutputCell_iff_unstable (T : Finset (Fin n)) (p : Fin n → Circle) :
    CliffordOutputCell (-maximum) T p ↔
      ∀ j, p j ∈ hA.flow.unstableSet (cliffordCriticalPoint maximum (-maximum) T j) := by
  constructor
  · intro h j
    by_cases hj : j ∈ T
    · simpa [cliffordCriticalPoint, hj, hA.unstableSet_sphereHeight_self]
        using (show p j ≠ -maximum by simpa [CliffordOutputCell, hj] using h j)
    · simpa [cliffordCriticalPoint, hj, hA.unstableSet_sphereHeight_neg]
        using (show p j = -maximum by simpa [CliffordOutputCell, hj] using h j)
  · intro h j
    by_cases hj : j ∈ T
    · simpa [CliffordOutputCell, cliffordCriticalPoint, hj, hA.unstableSet_sphereHeight_self]
        using h j
    · simpa [CliffordOutputCell, cliffordCriticalPoint, hj, hA.unstableSet_sphereHeight_neg]
        using h j

/-- AD08, adaptation. The actual circle height Morse complex has zero mod-two
boundary for every adapted field, by the integrated actual sphere Morse computation. -/
theorem circleHeight_morseBoundary_zero :
    hA.isMorseSmale_sphereHeight.morseBoundary (isMorse_sphereHeight (n := 1) maximum) = 0 :=
  hA.isMorseSmale_sphereHeight.morseBoundary_sphereHeight _

/-- CE04, construction-existence; AD08, adaptation. The actual two-marked hemisphere
orbits incident with the actual stable and unstable product Morse flow cells. -/
abbrev CliffordFlowHemisphereIncidence (v : Fin n × Bool) (S T : Finset (Fin n)) :=
  {u : ProductTwiceMarkedModuli v //
    (∀ j, (productTwiceMarkedEvaluationEquiv v u).val.1 j ∈
      hA.flow.stableSet (cliffordCriticalPoint maximum (-maximum) S j)) ∧
    (∀ j, (productTwiceMarkedEvaluationEquiv v u).val.2 j ∈
      hA.flow.unstableSet (cliffordCriticalPoint maximum (-maximum) T j))}

/-- AD08, adaptation. The explicit product-cell incidence is exactly actual Morse
flow incidence on the same actual geometric disc orbit. -/
def cliffordFlowHemisphereIncidenceEquiv (v : Fin n × Bool) (S T : Finset (Fin n)) :
    CliffordFlowHemisphereIncidence maximum hA v S T ≃
      CliffordHemisphereIncidence maximum (-maximum) v S T where
  toFun u := ⟨u.val, (cliffordInputCell_iff_stable maximum hA S _).mpr u.property.1,
    (cliffordOutputCell_iff_unstable maximum hA T _).mpr u.property.2⟩
  invFun u := ⟨u.val, (cliffordInputCell_iff_stable maximum hA S _).mp u.property.1,
    (cliffordOutputCell_iff_unstable maximum hA T _).mp u.property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- AD08, adaptation. The full rigid Maslov-two incidence count against actual circle
Morse flow cells is one precisely on removal of the active coordinate and zero
elsewhere. No comparison of a fictitious matrix or an unrelated cohomology is used. -/
theorem cliffordFlowHemisphereIncidence_card (v : Fin n × Bool) (S T : Finset (Fin n))
    (hdim : T.card + 1 = S.card) :
    Nat.card (CliffordFlowHemisphereIncidence maximum hA v S T) =
      if v.1 ∈ S ∧ T = S.erase v.1 then 1 else 0 := by
  rw [Nat.card_congr (cliffordFlowHemisphereIncidenceEquiv maximum hA v S T)]
  exact cliffordHemisphereIncidence_card maximum (-maximum) (circleHeight_poles_ne maximum)
    v S T hdim

/-- AD08, adaptation. The actual rigid Morse-flow hemisphere incidence fibres are
finite; finiteness follows from the exhaustive disc calculation. -/
theorem cliffordFlowHemisphereIncidence_finite (v : Fin n × Bool) (S T : Finset (Fin n))
    (hdim : T.card + 1 = S.card) :
    Finite (CliffordFlowHemisphereIncidence maximum hA v S T) := by
  let := cliffordHemisphereIncidence_finite maximum (-maximum) (circleHeight_poles_ne maximum)
    v S T hdim
  exact Finite.of_injective (cliffordFlowHemisphereIncidenceEquiv maximum hA v S T)
    (cliffordFlowHemisphereIncidenceEquiv maximum hA v S T).injective

variable {k : Type} [Field k]

/-- AD08, adaptation. The actual Maslov-two unary entry, computed from the finite
geometric Morse-flow incidence fibres with the integrated hemisphere weights. -/
def cliffordMaslovTwoUnaryEntry (q roots : Fin n → kˣ) (S T : Finset (Fin n))
    (_hdim : T.card + 1 = S.card) : k :=
  ∑ v : Fin n × Bool,
    (Nat.card (CliffordFlowHemisphereIncidence maximum hA v S T) : k) *
      equatorHemisphereWeight q roots v

/-- AD08, adaptation. The full actual Maslov-two weighted unary matrix is the sum
of the two hemisphere weights for each permissible removed Morse coordinate. -/
theorem cliffordMaslovTwoUnaryEntry_eq (q roots : Fin n → kˣ) (S T : Finset (Fin n))
    (hdim : T.card + 1 = S.card) :
    cliffordMaslovTwoUnaryEntry maximum hA q roots S T hdim =
      ∑ i : Fin n, if i ∈ S ∧ T = S.erase i then
        equatorHemisphereWeight q roots (i, false) +
          equatorHemisphereWeight q roots (i, true) else 0 := by
  classical
  rw [cliffordMaslovTwoUnaryEntry, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  rw [cliffordFlowHemisphereIncidence_card maximum hA _ S T hdim,
    cliffordFlowHemisphereIncidence_card maximum hA _ S T hdim]
  by_cases h : i ∈ S ∧ T = S.erase i <;> simp [h, add_comm]

variable [CharP k 2]

/-- AD08, adaptation. The actual Maslov-two unary entries vanish at the critical
local system in characteristic two, from the computed incidence and actual weights. -/
theorem cliffordMaslovTwoUnaryEntry_zero (q roots : Fin n → kˣ)
    (hroot : ∀ i, (roots i : k) ^ 2 = (q i : k)) (S T : Finset (Fin n))
    (hdim : T.card + 1 = S.card) :
    cliffordMaslovTwoUnaryEntry maximum hA q roots S T hdim = 0 := by
  rw [cliffordMaslovTwoUnaryEntry_eq maximum hA q roots S T hdim]
  simp only [Pearl.criticalHemispherePair_zero q roots hroot, ite_self, Finset.sum_const_zero]

/-- CE04, construction-existence; AD08, adaptation. A step of an actual finite
one-coordinate pearl trace: a nonnegative-time flow segment, an unstable or stable
half-trajectory, or a jump between two actual boundary marks of a supplied disc. -/
def CirclePearlTraceStep (us : List (EquatorTorusDisc n)) (j : Fin n) (x y : Circle) : Prop :=
  (∃ t : ℝ, 0 ≤ t ∧ hA.flow t x = y) ∨
    y ∈ hA.flow.unstableSet x ∨ x ∈ hA.flow.stableSet y ∨
      ∃ u ∈ us, ∃ w z : Circle, x = u.boundaryValue w j ∧ y = u.boundaryValue z j

/-- AD08, adaptation. Across every actual trace step in a degree-zero coordinate,
the height decreases. The disc jumps preserve the value by actual disc classification. -/
theorem circlePearlTraceStep_height_le (us : List (EquatorTorusDisc n)) (j : Fin n)
    (hz : cliffordCoordinateDegree us j = 0) {x y : Circle}
    (h : CirclePearlTraceStep maximum hA us j x y) :
    sphereHeight maximum y ≤ sphereHeight maximum x := by
  rcases h with ⟨t, ht, rfl⟩ | h | h | ⟨u, hu, w, z, rfl, rfl⟩
  · simpa using hA.antitone_flow x ht
  · exact Flow.le_of_mem_unstableSet_of_antitone h
      (isMorse_sphereHeight (n := 1) maximum).contMDiff.continuous.continuousAt
      (hA.antitone_flow y)
  · exact Flow.le_of_mem_stableSet_of_antitone h
      (isMorse_sphereHeight (n := 1) maximum).contMDiff.continuous.continuousAt
      (hA.antitone_flow x)
  · rw [cliffordCoordinateDegree_zero_boundary_eq us j hz u hu w z]

/-- AD08, adaptation. Every finite sequence of the actual permitted trace steps
decreases height in each coordinate with zero total disc degree. -/
theorem circlePearlTrace_height_le (us : List (EquatorTorusDisc n)) (j : Fin n)
    (hz : cliffordCoordinateDegree us j = 0) {x y : Circle}
    (h : Relation.ReflTransGen (CirclePearlTraceStep maximum hA us j) x y) :
    sphereHeight maximum y ≤ sphereHeight maximum x := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (circlePearlTraceStep_height_le maximum hA us j hz hstep).trans ih

/-- CE04, construction-existence; AD08, adaptation. A trace realization of the actual
component list, from the output critical point to the input critical point in every
coordinate, including finite and half-infinite descending Morse segments. -/
def CliffordTraceRealization (us : List (EquatorTorusDisc n)) (S T : Finset (Fin n)) : Prop :=
  ∀ j, Relation.ReflTransGen (CirclePearlTraceStep maximum hA us j)
    (cliffordCriticalPoint maximum (-maximum) T j)
    (cliffordCriticalPoint maximum (-maximum) S j)

/-- AD08, adaptation. The untouched-coordinate endpoint premise is proved from the
explicit actual gradient/disc trace relation. Native pearl-to-trace realization remains
the separate CE04 input, rather than being silently assumed by this theorem. -/
theorem untouchedCoordinateMonotonicity_of_trace (us : List (EquatorTorusDisc n))
    (S T : Finset (Fin n)) (h : CliffordTraceRealization maximum hA us S T) :
    UntouchedCoordinateMonotonicity us S T := by
  intro j hz hjS
  by_contra hjT
  have he := circlePearlTrace_height_le maximum hA us j hz (h j)
  simp only [cliffordCriticalPoint, ite_eq_left hjS, ite_eq_right hjT,
    sphereHeight_self] at he
  norm_num at he

/-- AD08, adaptation. Actual trace geometry and the rigid unary index equation
exclude every multi-disc or higher-Maslov contribution in a reduced Clifford list. -/
theorem cliffordUnary_classification_of_trace (us : List (EquatorTorusDisc n))
    (hreduced : ∀ u ∈ us, u.relClass ≠ 0) (hne : us ≠ []) (S T : Finset (Fin n))
    (h : CliffordTraceRealization maximum hA us S T)
    (hdim : (T.card : ℤ) + equatorTorusRelativeMaslov n (cliffordComponentClass us) =
      (S.card : ℤ) + 1) :
    ∃ (u : EquatorTorusDisc n) (v : Fin n × Bool),
      us = [u] ∧ u.relClass = hemisphereClass v ∧ v.1 ∈ S ∧ T = S.erase v.1 :=
  cliffordUnary_nonempty_classification us hreduced hne S T
    (untouchedCoordinateMonotonicity_of_trace maximum hA us S T h) hdim

end JainFirst.PaperFaithful.Pearl2
