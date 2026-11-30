module

public import JainFirst.Unconditional.OrdinaryPearl.AntidiagonalUnaryFamily

/-!
# Realization of the ordinary antidiagonal unary family

`AntidiagonalConfiguration J M i z` is the whole space of actual unbroken unary
configurations from the output label `z` to the input label `i`: the complete
trajectories of the fixed field modulo time translation, and the actual pearl strings of
every length and every class. Each configuration has its actual integral class and its
expected dimension `deg z - deg i + μ - 1`.

* `ordinaryAntidiagonalUnaryRealization`: the literal family
  `ordinaryAntidiagonalUnaryFamily J M` is equivalent, class-preservingly, to the
  expected-dimension-zero locus of the actual configuration space.
* `AntidiagonalConfiguration.expectedDimension_odd`: every actual configuration has odd
  expected dimension. Hence the counted locus is the entire zero-dimensional locus, and that
  locus is empty for every target structure and every ordinary Morse datum.
* Positive control: for the height datum the actual pure configurations from the maximum
  to the minimum form a nonempty space (one for each equator point), of expected
  dimension one, so they are correctly not counted.
* Negative control: the empty family satisfies the same consumed predicate
  `AntidiagonalUnaryRigidIndex`. The consumed predicate therefore does not certify
  provenance; the realization theorem above is what does. `LocalComplexCanonical` shows
  that every family satisfying it has literally the same count complex.
-/

public noncomputable section

open Function Metric Set TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl2.MorseCarriers
open JainFirst.PaperFaithful.Pearl (MapFamily AntidiagonalUnaryRigidIndex)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

local notation "Jₐ" => SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere)

/-- All actual unbroken unary configurations from output label `z` to input label `i`:
complete trajectories modulo translation, or pearl strings of any length and class. -/
abbrev AntidiagonalConfiguration (J : Jₐ) (M : AntidiagonalMorseDatum) (i z : Fin 2) :=
  Quotient (CompleteTrajectory.translationSetoid M.field (M.critical z) (M.critical i)) ⊕
    Σ n : ℕ, AntidiagonalString J M i z n

namespace AntidiagonalConfiguration

variable {J : Jₐ} {M : AntidiagonalMorseDatum} {i z : Fin 2}

/-- The actual integral class: zero for a pure trajectory, the sum of the disc classes for
a string. -/
def relClass : AntidiagonalConfiguration J M i z → AntidiagonalDiscClass :=
  Sum.elim (fun _ ↦ 0) (fun a ↦ a.2.relClass)

/-- The expected dimension in the ordinary cohomological grading. -/
def expectedDimension (c : AntidiagonalConfiguration J M i z) : ℤ :=
  antidiagonalPearlDegree z - antidiagonalPearlDegree i +
    antidiagonalRelativeMaslov c.relClass - 1

/-- Every actual configuration has odd expected dimension. -/
theorem expectedDimension_odd (c : AntidiagonalConfiguration J M i z) :
    Odd c.expectedDimension := by
  obtain ⟨r, hr⟩ := four_dvd_antidiagonalRelativeMaslov c.relClass
  refine ⟨(z.val : ℤ) - i.val + 2 * r - 1, ?_⟩
  change 2 * (z.val : ℤ) - 2 * (i.val : ℤ) + antidiagonalRelativeMaslov c.relClass - 1 = _
  rw [hr]
  ring

/-- No actual configuration lies in the zero-dimensional locus. -/
theorem expectedDimension_ne_zero (c : AntidiagonalConfiguration J M i z) :
    c.expectedDimension ≠ 0 := by
  obtain ⟨r, hr⟩ := c.expectedDimension_odd
  omega

end AntidiagonalConfiguration

/-- The pure part of the family is the trajectory slice; it is empty because the labels
have even Morse indices, as is the zero-dimensional pure locus. -/
@[expose] def pureRealization (J : Jₐ) (M : AntidiagonalMorseDatum) (i z : Fin 2) :
    AntidiagonalPureFibre M i z ≃
      {q : Quotient (CompleteTrajectory.translationSetoid M.field (M.critical z) (M.critical i)) //
        AntidiagonalConfiguration.expectedDimension (Sum.inl q : AntidiagonalConfiguration J M i z) = 0} :=
  let := antidiagonalPureFibre_isEmpty M i z
  let : IsEmpty {q : Quotient (CompleteTrajectory.translationSetoid M.field (M.critical z)
      (M.critical i)) // AntidiagonalConfiguration.expectedDimension (Sum.inl q : AntidiagonalConfiguration J M i z) = 0} :=
    ⟨fun q ↦ AntidiagonalConfiguration.expectedDimension_ne_zero _ q.property⟩
  Equiv.equivOfIsEmpty _ _

/-- The positive part of the family is literally the string locus of expected dimension
zero. -/
@[expose] def positiveRealization (J : Jₐ) (M : AntidiagonalMorseDatum) (i z : Fin 2) :
    AntidiagonalPositiveFibre J M i z ≃
      {a : Σ n : ℕ, AntidiagonalString J M i z n //
        AntidiagonalConfiguration.expectedDimension (Sum.inr a : AntidiagonalConfiguration J M i z) = 0} where
  toFun a := ⟨⟨a.1, a.2.val⟩, by
    have h := a.2.property
    change antidiagonalPearlDegree z - antidiagonalPearlDegree i +
      antidiagonalRelativeMaslov a.2.val.relClass - 1 = 0
    omega⟩
  invFun a := ⟨a.val.1, a.val.2, by
    have h := a.property
    change antidiagonalPearlDegree z - antidiagonalPearlDegree i +
      antidiagonalRelativeMaslov a.val.2.relClass - 1 = 0 at h
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Realization.** The literal ordinary family is equivalent to the expected-dimension-zero
locus of the whole actual unary configuration space. -/
@[expose] def ordinaryAntidiagonalUnaryRealization (J : Jₐ) (M : AntidiagonalMorseDatum) (i z : Fin 2) :
    (ordinaryAntidiagonalUnaryFamily J M).moduli i z ≃
      {c : AntidiagonalConfiguration J M i z // c.expectedDimension = 0} :=
  (Equiv.sumCongr (pureRealization J M i z) (positiveRealization J M i z)).trans
    (Equiv.subtypeSum (p := fun c : AntidiagonalConfiguration J M i z ↦
      c.expectedDimension = 0)).symm

/-- The realization preserves the integral class. -/
theorem ordinaryAntidiagonalUnaryRealization_relClass (J : Jₐ) (M : AntidiagonalMorseDatum)
    (i z : Fin 2) (u : (ordinaryAntidiagonalUnaryFamily J M).moduli i z) :
    (ordinaryAntidiagonalUnaryRealization J M i z u).val.relClass =
      (ordinaryAntidiagonalUnaryFamily J M).relClass i z u := by
  cases u with
  | inl a => exact ((antidiagonalPureFibre_isEmpty M i z).false a).elim
  | inr a => rfl

/-- The realization sends each counted string to the same actual string: the same beads
with their marked disc orbits and boundary evaluations, flow times, edges and labels. -/
theorem ordinaryAntidiagonalUnaryRealization_inr (J : Jₐ) (M : AntidiagonalMorseDatum)
    (i z : Fin 2) (a : AntidiagonalPositiveFibre J M i z) :
    ordinaryAntidiagonalUnaryRealization J M i z (Sum.inr a) =
      ⟨Sum.inr ⟨a.1, a.2.val⟩, (positiveRealization J M i z a).property⟩ :=
  rfl

/-- The zero-dimensional locus of actual configurations is empty for every structure and
every ordinary Morse datum. -/
theorem antidiagonal_zeroDimensionalLocus_isEmpty (J : Jₐ) (M : AntidiagonalMorseDatum)
    (i z : Fin 2) :
    IsEmpty {c : AntidiagonalConfiguration J M i z // c.expectedDimension = 0} :=
  ⟨fun c ↦ c.val.expectedDimension_ne_zero c.property⟩

section Controls

/-- **Positive control.** For the height datum the actual pure configurations from the
maximum (label `1`) to the minimum (label `0`) exist. They have expected dimension one. -/
theorem height_pureConfiguration_nonempty (v : UnitSphere)
    (X : (x : UnitSphere) → TangentSpace (𝓡 2) x)
    (hX : IsAdaptedPseudoGradient (sphereHeight v) X) :
    Nonempty (Quotient (CompleteTrajectory.translationSetoid
      (AntidiagonalMorseDatum.height v X hX).field
      ((AntidiagonalMorseDatum.height v X hX).critical 1)
      ((AntidiagonalMorseDatum.height v X hX).critical 0))) := by
  have hv : ⟪(v : Vec3), (v : Vec3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v]
    norm_num
  have hconn : IsPreconnected (sphere (0 : Vec3) 1) :=
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) (0 : Vec3) zero_le_one).isPreconnected
  have hmem : (0 : ℝ) ∈ Icc ⟪((-v : UnitSphere) : Vec3), (v : Vec3)⟫ ⟪(v : Vec3), (v : Vec3)⟫ := by
    rw [coe_neg_sphere, inner_neg_left, hv]
    constructor <;> norm_num
  obtain ⟨x, hx, hx0⟩ := hconn.intermediate_value (-v).property v.property
    (f := fun y : Vec3 ↦ ⟪y, (v : Vec3)⟫) (continuous_id.inner continuous_const).continuousOn hmem
  have hslice : (⟨x, hx⟩ : UnitSphere) ∈ hX.morseTrajectorySlice v (-v) := by
    rw [hX.morseTrajectorySlice_sphereHeight]
    change sphereHeight v ⟨x, hx⟩ = 0
    rw [sphereHeight_apply]
    exact hx0
  have hdrop : sphereHeight v (-v) < sphereHeight v v := by
    simp only [sphereHeight_apply, coe_neg_sphere, inner_neg_left, hv]
    norm_num
  exact ⟨(CompleteTrajectory.translationQuotientEquivSlice hX v (-v) hdrop).symm ⟨_, hslice⟩⟩

theorem height_pureConfiguration_expectedDimension (J : Jₐ) (v : UnitSphere)
    (X : (x : UnitSphere) → TangentSpace (𝓡 2) x)
    (hX : IsAdaptedPseudoGradient (sphereHeight v) X)
    (q : Quotient (CompleteTrajectory.translationSetoid
      (AntidiagonalMorseDatum.height v X hX).field
      ((AntidiagonalMorseDatum.height v X hX).critical 1)
      ((AntidiagonalMorseDatum.height v X hX).critical 0))) :
    AntidiagonalConfiguration.expectedDimension
      (Sum.inl q : AntidiagonalConfiguration J (AntidiagonalMorseDatum.height v X hX) 0 1) = 1 := by
  change antidiagonalPearlDegree 1 - antidiagonalPearlDegree 0 + antidiagonalRelativeMaslov 0 - 1 = 1
  rw [map_zero]
  rfl

/-- **Negative control.** The empty family also satisfies the consumed predicate. -/
def emptyAntidiagonalFamily : MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass where
  moduli _ _ := PEmpty
  relClass _ _ := PEmpty.elim

theorem emptyAntidiagonalFamily_rigidIndex : AntidiagonalUnaryRigidIndex emptyAntidiagonalFamily :=
  fun _ _ u ↦ PEmpty.elim u

end Controls

end JainFirst.Unconditional.OrdinaryPearl
