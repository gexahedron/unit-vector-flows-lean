module

public import JainFirst.PaperFaithful.Pearl.AntidiagonalUnaryComplex
public import JainFirst.Floer.AntidiagonalCounts
public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
public import TauCeti.Geometry.Manifold.Morse.Sphere.Boundary
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import all JainFirst.Floer.AntidiagonalCounts

/-!
# The ordinary antidiagonal unary pearl family

The antidiagonal `{(x, -x)}` in the product of two round spheres is read on its first
sphere coordinate. An ordinary perfect Morse datum on that sphere consists of a Morse
function, an adapted pseudo-gradient and its two critical points, labelled by their
Morse indices `0` and `2`. For an arbitrary target structure `J` an actual unary pearl
string is a nonempty ordered chain of nonconstant-class two-marked `J`-holomorphic disc
orbits with boundary on the antidiagonal, joined by positive-length flow segments of the
fixed field, with the incoming half-trajectory from the output critical point and the
outgoing half-trajectory into the input critical point. Its class is the sum of the actual
relative classes of its discs, read in the antidiagonal pair.

The unary family is the Biran--Cornea unary moduli in expected dimension zero: the pure
Morse trajectory slice when the indices differ by one, and the actual strings whose
total Maslov index satisfies the rigid degree equation. This is the same cut by expected
dimension as the ordinary trine family `Pearl2.OrdinaryUnary.ordinaryUnaryFamily`.

The individual solution-index theorem `AntidiagonalUnaryRigidIndex` holds for this literal
family, for every structure `J` and every ordinary Morse datum. The existing consumer then
gives emptiness, finiteness, zero weighted differential and nonzero even homology.
No regularity is needed: the actual Maslov index of every string is divisible by four,
so its expected dimension is odd.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl2.MorseCarriers
open JainFirst.PaperFaithful.Pearl (MapFamily AntidiagonalUnaryRigidIndex antidiagonalUnaryComplex
  antidiagonalUnaryComplex_even_nonzero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

/-- An ordinary perfect Morse datum on the antidiagonal, written on its first sphere
coordinate. The label `k` is the critical point of Morse index `2 k`. -/
structure AntidiagonalMorseDatum where
  /-- The Morse function. -/
  function : UnitSphere → ℝ
  /-- The adapted pseudo-gradient whose flow is used on every edge. -/
  field : (x : UnitSphere) → TangentSpace (𝓡 2) x
  /-- The field is adapted to the function. -/
  adapted : IsAdaptedPseudoGradient function field
  /-- The critical point carrying each generator label. -/
  critical : Fin 2 → UnitSphere
  /-- The function is perfect: its critical points are exactly the two labels. -/
  criticalPoints_eq : criticalPoints (𝓡 2) function = range critical
  /-- The label `k` has Morse index `2 k`. -/
  index : ∀ k, manifoldMorseIndex (𝓡 2) function (critical k) = 2 * k.val

namespace AntidiagonalMorseDatum

/-- The height function in direction `v`, with any adapted pseudo-gradient. The minimum
`-v` carries label `0` and the maximum `v` carries label `1`. -/
@[expose] def height (v : UnitSphere) (X : (x : UnitSphere) → TangentSpace (𝓡 2) x)
    (hX : IsAdaptedPseudoGradient (sphereHeight v) X) : AntidiagonalMorseDatum where
  function := sphereHeight v
  field := X
  adapted := hX
  critical := ![-v, v]
  criticalPoints_eq := by
    rw [criticalPoints_sphereHeight]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h.symm
  index k := by
    fin_cases k <;> simp

/-- An ordinary perfect Morse datum on the antidiagonal exists for every direction. -/
theorem exists_height (v : UnitSphere) :
    ∃ X : (x : UnitSphere) → TangentSpace (𝓡 2) x,
      IsAdaptedPseudoGradient (sphereHeight v) X :=
  (isMorse_sphereHeight (n := 2) v).exists_isAdaptedPseudoGradient

/-- A selected height datum in direction `v`. -/
@[expose] def selectedHeight (v : UnitSphere) : AntidiagonalMorseDatum :=
  height v (exists_height v).choose (exists_height v).choose_spec

theorem selectedHeight_critical (v : UnitSphere) :
    (selectedHeight v).critical = ![-v, v] :=
  rfl

end AntidiagonalMorseDatum

local notation "Jₐ" => SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere)

/-- The actual relative class in the subset presentation, read in the antidiagonal pair
by the pair homeomorphism `antidiagonalCoordinates`. -/
@[expose] def antidiagonalPairClass : DiscClass antidiagonal →+ AntidiagonalDiscClass :=
  (TopPair.singularHomologyMap antidiagonalCoordinates (ModuleCat.of ℤ ℤ) 2).hom.toAddMonoidHom

theorem antidiagonalRelativeMaslov_pairClass (B : DiscClass antidiagonal) :
    antidiagonalRelativeMaslov (antidiagonalPairClass B) = antidiagonalMaslov B := by
  unfold antidiagonalMaslov
  rfl

/-- An actual nonzero relative class with an ordered two-marked conformal orbit of
`J`-holomorphic discs with boundary on the antidiagonal. -/
structure AntidiagonalBead (J : Jₐ) where
  /-- The relative class in the subset presentation. -/
  relClass : DiscClass antidiagonal
  /-- The two-marked disc orbit in that class. -/
  orbit : DiscModuli (L := antidiagonal) J 2 relClass
  /-- The class is not that of a constant disc. -/
  nonzero : relClass ≠ 0

namespace AntidiagonalBead

variable {J : Jₐ}

/-- The boundary value at a mark, read on the first sphere coordinate. -/
def eval (u : AntidiagonalBead J) (m : Fin 2) : UnitSphere :=
  (DiscModuli.eval m u.orbit).val.1

/-- The second sphere coordinate of each boundary value is the antipode. -/
theorem eval_snd (u : AntidiagonalBead J) (m : Fin 2) :
    (DiscModuli.eval m u.orbit).val.2 = -u.eval m :=
  (DiscModuli.eval m u.orbit).property

end AntidiagonalBead

/-- An actual unbroken positive ordinary antidiagonal pearl string with `n` internal
edges. Flow runs from the output critical point through the beads to the input
critical point, as in the ordinary trine family. -/
structure AntidiagonalString (J : Jₐ) (M : AntidiagonalMorseDatum) (i z : Fin 2) (n : ℕ) where
  /-- The ordered beads. -/
  bead : Fin (n + 1) → AntidiagonalBead J
  /-- The positive internal flow times. -/
  duration : Fin n → Ioi (0 : ℝ)
  /-- Each internal edge is the actual flow for its duration. -/
  attachment : ∀ j, M.adapted.flow (duration j).val ((bead j.castSucc).eval 1) =
    (bead j.succ).eval 0
  /-- The incoming half-trajectory from the output critical point. -/
  output : BackwardEdge M.field ((bead 0).eval 0) (M.critical z)
  /-- The outgoing half-trajectory into the input critical point. -/
  input : ForwardEdge M.field ((bead (Fin.last n)).eval 1) (M.critical i)

namespace AntidiagonalString

variable {J : Jₐ} {M : AntidiagonalMorseDatum} {i z : Fin 2} {n : ℕ}

/-- The class of the whole actual string: the sum of its actual disc classes. -/
def relClass (a : AntidiagonalString J M i z n) : AntidiagonalDiscClass :=
  ∑ j, antidiagonalPairClass (a.bead j).relClass

/-- The Maslov index of a string is the sum of the actual disc Maslov indices. -/
theorem maslov_relClass (a : AntidiagonalString J M i z n) :
    antidiagonalRelativeMaslov a.relClass = ∑ j, antidiagonalMaslov (a.bead j).relClass := by
  rw [relClass, map_sum]
  rfl

/-- The total Maslov index of every actual string is divisible by four. -/
theorem four_dvd_maslov (a : AntidiagonalString J M i z n) :
    4 ∣ antidiagonalRelativeMaslov a.relClass :=
  four_dvd_antidiagonalRelativeMaslov _

/-- No actual string has expected dimension zero: the expected dimension is odd. -/
theorem degree_ne (a : AntidiagonalString J M i z n) :
    antidiagonalPearlDegree z + antidiagonalRelativeMaslov a.relClass ≠
      antidiagonalPearlDegree i + 1 := by
  intro he
  obtain ⟨r, hr⟩ := a.four_dvd_maslov
  rw [hr] at he
  change 2 * (z.val : ℤ) + 4 * r = 2 * (i.val : ℤ) + 1 at he
  omega

end AntidiagonalString

/-- Expected-dimension-zero positive strings, in the ordinary cohomological grading. -/
abbrev AntidiagonalPositiveFibre (J : Jₐ) (M : AntidiagonalMorseDatum) (i z : Fin 2) :=
  Σ n : ℕ, {a : AntidiagonalString J M i z n //
    antidiagonalPearlDegree z + antidiagonalRelativeMaslov a.relClass =
      antidiagonalPearlDegree i + 1}

/-- The actual pure Morse portion: the middle-level trajectory slice from the output
critical point to the input critical point, retained when the indices differ by one. -/
abbrev AntidiagonalPureFibre (M : AntidiagonalMorseDatum) (i z : Fin 2) :=
  Subtype (fun _ : M.adapted.morseTrajectorySlice (M.critical z) (M.critical i) ↦
    antidiagonalPearlDegree i + 1 = antidiagonalPearlDegree z)

/-- The literal ordinary antidiagonal unary family for one target structure and one
ordinary Morse datum. -/
@[expose] def ordinaryAntidiagonalUnaryFamily (J : Jₐ) (M : AntidiagonalMorseDatum) :
    MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass where
  moduli i z := AntidiagonalPureFibre M i z ⊕ AntidiagonalPositiveFibre J M i z
  relClass _ _ := Sum.elim (fun _ ↦ 0) (fun a ↦ a.2.val.relClass)

/-- **The individual solution-index theorem** for the actual ordinary antidiagonal unary
family, for every target structure and every ordinary perfect Morse datum. -/
theorem ordinaryAntidiagonalUnary_rigidIndex (J : Jₐ) (M : AntidiagonalMorseDatum) :
    AntidiagonalUnaryRigidIndex (ordinaryAntidiagonalUnaryFamily J M) := by
  intro i z u
  cases u with
  | inl a =>
    change antidiagonalPearlDegree z + antidiagonalRelativeMaslov 0 =
      antidiagonalPearlDegree i + 1
    rw [map_zero, add_zero]
    exact a.property.symm
  | inr a => exact a.2.property

/-- The pure Morse portion is empty since both labels have even Morse index. -/
theorem antidiagonalPureFibre_isEmpty (M : AntidiagonalMorseDatum) (i z : Fin 2) :
    IsEmpty (AntidiagonalPureFibre M i z) :=
  ⟨fun a ↦ by
    have h := a.property
    change 2 * (i.val : ℤ) + 1 = 2 * (z.val : ℤ) at h
    omega⟩

/-- The positive portion is empty by four-divisibility of the actual Maslov index. -/
theorem antidiagonalPositiveFibre_isEmpty (J : Jₐ) (M : AntidiagonalMorseDatum) (i z : Fin 2) :
    IsEmpty (AntidiagonalPositiveFibre J M i z) :=
  ⟨fun a ↦ a.2.val.degree_ne a.2.property⟩

section Complex

variable {k : Type} [Field k] [CharP k 2] (J : Jₐ) (M : AntidiagonalMorseDatum)
  (w : AntidiagonalDiscClass →+ Additive kˣ)

/-- The count complex of the literal ordinary antidiagonal unary family. -/
abbrev ordinaryAntidiagonalUnaryComplex : FloerTensor.PeriodicComplex k :=
  antidiagonalUnaryComplex (ordinaryAntidiagonalUnaryFamily J M)
    (ordinaryAntidiagonalUnary_rigidIndex J M) w

theorem ordinaryAntidiagonalUnaryComplex_even_nonzero :
    Nontrivial ((ordinaryAntidiagonalUnaryComplex J M w).homology 0) :=
  antidiagonalUnaryComplex_even_nonzero _ _ w

end Complex

end JainFirst.Unconditional.OrdinaryPearl
