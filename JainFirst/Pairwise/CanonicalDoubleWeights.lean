module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Canonical relative weights from doubled sphere classes

Let `j : S →+ A` be an injective sphere-to-relative-class map, with every
doubled relative class in its image. The actual unique sphere lift of `2a`
is an additive map. A square root of the prescribed sphere character
therefore constructs the relative character without a relative basis.

For coefficients in a characteristic-two field, every extension of the
sphere character is unique. In particular its naturality and antipodal
inversion need only the sphere action; no sign theorem for each relative
intersection coordinate is needed.

The geometric use is the already available short exact sequence of the
trine pair. This file constructs the algebraic maps; it does not postulate
or reconstruct a singular-homology exact sequence.
-/

noncomputable section

namespace JainFirst.Pairwise.CanonicalDoubleWeights

variable {S A G : Type*} [AddCommGroup S] [AddCommGroup A] [AddCommGroup G]

/-- The usual exact sequence supplies doubled sphere lifts whenever its
boundary group is annihilated by two. -/
theorem double_lift_exists_of_exact {Q : Type*} [AddCommGroup Q]
    (j : S →+ A) (boundary : A →+ Q) (hexact : Function.Exact j boundary)
    (hQ : ∀ q : Q, (2 : ℕ) • q = 0) (a : A) :
    ∃ s : S, j s = (2 : ℕ) • a := by
  apply (hexact ((2 : ℕ) • a)).mp
  rw [map_nsmul, hQ]

/-- The trine quotient `ZMod 2` needs no choice of its generator. -/
theorem double_lift_exists_of_zmod_two
    (j : S →+ A) (boundary : A →+ ZMod 2) (hexact : Function.Exact j boundary)
    (a : A) : ∃ s : S, j s = (2 : ℕ) • a :=
  double_lift_exists_of_exact j boundary hexact (fun q => by exact CharTwo.two_nsmul q) a

/-- The unique absolute lift of twice a relative class. -/
def doubleLift (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a) : A →+ S where
  toFun a := Classical.choose (hdouble a)
  map_zero' := by
    apply hj
    simpa using Classical.choose_spec (hdouble 0)
  map_add' a b := by
    apply hj
    rw [map_add, Classical.choose_spec (hdouble (a+b)),
      Classical.choose_spec (hdouble a), Classical.choose_spec (hdouble b)]
    exact nsmul_add _ _ _

theorem doubleLift_spec (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a) (a : A) :
    j (doubleLift j hj hdouble a) = (2 : ℕ) • a :=
  Classical.choose_spec (hdouble a)

/-- Evaluation never depends on which doubled lift was supplied. -/
theorem doubleLift_eq (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a)
    {a : A} {s : S} (hs : j s = (2 : ℕ) • a) :
    doubleLift j hj hdouble a = s := by
  apply hj
  exact (doubleLift_spec j hj hdouble a).trans hs.symm

@[simp] theorem doubleLift_image (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a) (s : S) :
    doubleLift j hj hdouble (j s) = (2 : ℕ) • s := by
  apply doubleLift_eq
  exact map_nsmul j 2 s

/-- A commuting action on spheres and relative classes commutes with the lift. -/
theorem doubleLift_natural (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a)
    (f : A →+ A) (g : S →+ S) (hfg : ∀ s, f (j s) = j (g s)) (a : A) :
    doubleLift j hj hdouble (f a) = g (doubleLift j hj hdouble a) := by
  apply doubleLift_eq
  rw [← hfg, doubleLift_spec, map_nsmul]

/-- Sphere negation suffices for the sign of the whole lifted class. -/
theorem doubleLift_negation (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a)
    (rho : A →+ A) (hrho : ∀ s, rho (j s) = -(j s)) (a : A) :
    doubleLift j hj hdouble (rho a) = -(doubleLift j hj hdouble a) := by
  apply doubleLift_eq
  rw [map_neg, ← hrho, doubleLift_spec, map_nsmul]

/-- Compose the doubled sphere lift with a square-root sphere character. -/
def relativeCharacter (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a) (root : S →+ G) : A →+ G :=
  root.comp (doubleLift j hj hdouble)

theorem relativeCharacter_image (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a) (root : S →+ G) (s : S) :
    relativeCharacter j hj hdouble root (j s) = (2 : ℕ) • root s := by
  simp [relativeCharacter]

theorem relativeCharacter_of_lift (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a) (root : S →+ G)
    {a : A} {s : S} (hs : j s = (2 : ℕ) • a) :
    relativeCharacter j hj hdouble root a = root s := by
  simp only [relativeCharacter, AddMonoidHom.comp_apply, doubleLift_eq j hj hdouble hs]

theorem relativeCharacter_negation (j : S →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a) (root : S →+ G)
    (rho : A →+ A) (hrho : ∀ s, rho (j s) = -(j s)) (a : A) :
    relativeCharacter j hj hdouble root (rho a) =
      -(relativeCharacter j hj hdouble root a) := by
  simp [relativeCharacter, doubleLift_negation j hj hdouble rho hrho]

/-- Agreement on spheres determines a relative character if the target has
injective doubling. Injectivity of `j` is not needed for uniqueness. -/
theorem character_ext_of_double (j : S →+ A)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a)
    (hG : Function.Injective (fun g : G => (2 : ℕ) • g))
    {f g : A →+ G} (h : f.comp j = g.comp j) : f = g := by
  ext a
  apply hG
  obtain ⟨s, hs⟩ := hdouble a
  have h' := congrArg (fun k : S →+ G => k s) h
  simpa only [AddMonoidHom.comp_apply, hs, map_nsmul] using h'

variable {K : Type*} [Field K] [CharP K 2]

/-- Squaring is injective on the actual unit group of a characteristic-two field. -/
theorem units_square_injective : Function.Injective (fun u : Kˣ => u ^ 2) := by
  intro u v h
  apply Units.ext
  have h' : (u : K) ^ 2 = (v : K) ^ 2 := congrArg (fun w : Kˣ => (w : K)) h
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp h' with h' | h'
  · exact h'
  · simpa only [CharTwo.neg_eq] using h'

/-- The additive notation for unit-valued characters has injective doubling. -/
theorem units_double_injective :
    Function.Injective (fun u : Additive Kˣ => (2 : ℕ) • u) := by
  intro u v h
  change u.toMul = v.toMul
  apply units_square_injective
  exact congrArg Additive.toMul h

/-- The prescribed sphere values uniquely determine a unit-valued relative
character; no perfect closure or algebraic closure is required. -/
theorem unit_character_ext (j : S →+ A)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a)
    {f g : A →+ Additive Kˣ} (h : f.comp j = g.comp j) : f = g :=
  character_ext_of_double j hdouble units_double_injective h

/-- Uniqueness alone transports antipodal inversion from spheres. -/
theorem unit_character_negation (j : S →+ A)
    (hdouble : ∀ a : A, ∃ s : S, j s = (2 : ℕ) • a)
    (chi : A →+ Additive Kˣ) (rho : A →+ A)
    (hrho : ∀ s, rho (j s) = -(j s)) (a : A) : chi (rho a) = -(chi a) := by
  have h : chi.comp rho = -chi := by
    apply unit_character_ext j hdouble
    ext s
    simp [hrho]
  exact congrArg (fun f : A →+ Additive Kˣ => f a) h

variable {J : Type*} [Fintype J]

/-- The square-root sphere character is an actual finite product of the
original coefficients, not a chosen root in a larger field. -/
def sphereRootCharacter (lambda : J → Kˣ) : (J → ℤ) →+ Additive Kˣ where
  toFun d := Additive.ofMul (∏ i, lambda i ^ d i)
  map_zero' := by simp
  map_add' a b := by
    change Additive.ofMul (∏ i, lambda i ^ (a i + b i)) =
      Additive.ofMul ((∏ i, lambda i ^ a i) * (∏ i, lambda i ^ b i))
    simp [zpow_add, Finset.prod_mul_distrib]

omit [CharP K 2] in
theorem sphereRootCharacter_sq (lambda : J → Kˣ) (d : J → ℤ) :
    sphereRootCharacter (fun i => lambda i ^ 2) d =
      (2 : ℕ) • sphereRootCharacter lambda d := by
  change Additive.ofMul (∏ i, (lambda i ^ 2) ^ d i) =
    Additive.ofMul ((∏ i, lambda i ^ d i) ^ 2)
  simp [pow_two, mul_zpow, Finset.prod_mul_distrib]

omit [CharP K 2] in
/-- The canonical character extends the required square sphere weights. -/
theorem canonical_square_sphere_values
    (j : (J → ℤ) →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : J → ℤ, j s = (2 : ℕ) • a)
    (lambda : J → Kˣ) (s : J → ℤ) :
    relativeCharacter j hj hdouble (sphereRootCharacter lambda) (j s) =
      sphereRootCharacter (fun i => lambda i ^ 2) s := by
  rw [relativeCharacter_image, sphereRootCharacter_sq]

/-- Any already constructed relative character with the same sphere weights
is equal to the canonical doubled-lift construction. -/
theorem equals_canonical_character
    (j : (J → ℤ) →+ A) (hj : Function.Injective j)
    (hdouble : ∀ a : A, ∃ s : J → ℤ, j s = (2 : ℕ) • a)
    (lambda : J → Kˣ) (chi : A →+ Additive Kˣ)
    (hchi : ∀ s, chi (j s) = sphereRootCharacter (fun i => lambda i ^ 2) s) :
    chi = relativeCharacter j hj hdouble (sphereRootCharacter lambda) := by
  apply unit_character_ext j hdouble
  apply AddMonoidHom.ext
  intro s
  exact (hchi s).trans (canonical_square_sphere_values j hj hdouble lambda s).symm

section Trine

variable (j : (Fin 3 → ℤ) →+ A) (hj : Function.Injective j)
  (hdouble : ∀ a : A, ∃ s : Fin 3 → ℤ, j s = (2 : ℕ) • a)
  (I : A →+ (Fin 3 → ℤ))
  (hI : ∀ (s : Fin 3 → ℤ) (i : Fin 3), I (j s) i = s (i+1) + s (i+2))

include hI

omit [CharP K 2] [Field K] in
/-- The normalized pairwise-sum intersections determine the doubled sphere
coordinates without constructing a relative basis. -/
theorem doubleLift_trine_coordinates (a : A) (i : Fin 3) :
    doubleLift j hj hdouble a i = I a (i+1) + I a (i+2) - I a i := by
  have h (k : Fin 3) :
      doubleLift j hj hdouble a (k+1) + doubleLift j hj hdouble a (k+2) =
        2 * I a k := by
    rw [← hI, doubleLift_spec, map_nsmul]
    simp
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num at h0 h1 h2
  fin_cases i <;> norm_num <;> omega

omit [CharP K 2] in
/-- Minimal-disc labels evaluate the canonical character directly. -/
theorem canonical_trine_type_weight (lambda : Fin 3 → Kˣ) (a : A) (k : Fin 3)
    (ha : I a = Pi.single k 1) :
    (relativeCharacter j hj hdouble (sphereRootCharacter lambda) a).toMul =
      lambda (k+1) * lambda (k+2) / lambda k := by
  change (∏ i, lambda i ^ doubleLift j hj hdouble a i) = _
  simp_rw [doubleLift_trine_coordinates j hj hdouble I hI, ha]
  fin_cases k <;> simp [Fin.prod_univ_three, div_eq_mul_inv] <;> ac_rfl

omit [CharP K 2] in
/-- The common-circle filling with three intersection coordinates one has
the product hemisphere weight. -/
theorem canonical_trine_circle_weight (lambda : Fin 3 → Kˣ) (a : A)
    (ha : ∀ i, I a i = 1) :
    (relativeCharacter j hj hdouble (sphereRootCharacter lambda) a).toMul =
      ∏ i, lambda i := by
  change (∏ i, lambda i ^ doubleLift j hj hdouble a i) = _
  simp_rw [doubleLift_trine_coordinates j hj hdouble I hI, ha]
  simp

end Trine

section CyclicFilling

variable (j : (Fin 3 → ℤ) →+ A) (hj : Function.Injective j)
  (hdouble : ∀ a : A, ∃ s : Fin 3 → ℤ, j s = (2 : ℕ) • a)

/-- Cyclic rotation of the three absolute sphere coordinates. -/
def cycleCoordinates : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) where
  toFun s i := s (i+1)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Field K] [CharP K 2] in
/-- The absolute sphere normalization determines the Maslov index of every
relative class using its doubled lift. -/
theorem maslov_from_doubleLift (mu : A →+ ℤ)
    (hmu : ∀ s, mu (j s) = 4 * ∑ i, s i) (a : A) :
    mu a = 2 * ∑ i, doubleLift j hj hdouble a i := by
  have h := hmu (doubleLift j hj hdouble a)
  rw [doubleLift_spec, map_nsmul] at h
  simp only [nsmul_eq_mul] at h
  omega

omit [Field K] [CharP K 2] in
/-- A cyclically fixed class of Maslov index six has doubled sphere
coordinates `(1,1,1)`. No relative intersection coordinates are used. -/
theorem cyclic_maslov_six_doubleLift
    (rotate : A →+ A)
    (hrotate : ∀ s, rotate (j s) = j (cycleCoordinates s))
    (mu : A →+ ℤ) (hmu : ∀ s, mu (j s) = 4 * ∑ i, s i)
    (a : A) (hfixed : rotate a = a) (hsix : mu a = 6) :
    doubleLift j hj hdouble a = fun _ => 1 := by
  have hd := doubleLift_natural j hj hdouble rotate cycleCoordinates hrotate a
  rw [hfixed] at hd
  have h0 := congrFun hd 0
  have h1 := congrFun hd 1
  change doubleLift j hj hdouble a 0 = doubleLift j hj hdouble a 1 at h0
  change doubleLift j hj hdouble a 1 = doubleLift j hj hdouble a 2 at h1
  have hm := maslov_from_doubleLift j hj hdouble mu hmu a
  rw [hsix, Fin.sum_univ_three] at hm
  funext i
  fin_cases i <;> norm_num <;> omega

omit [CharP K 2] in
/-- The common-circle monodromy comparison needs only cyclic symmetry and
the Maslov normalization of sphere classes. -/
theorem canonical_cyclic_filling_weight
    (rotate : A →+ A)
    (hrotate : ∀ s, rotate (j s) = j (cycleCoordinates s))
    (mu : A →+ ℤ) (hmu : ∀ s, mu (j s) = 4 * ∑ i, s i)
    (lambda : Fin 3 → Kˣ) (a : A) (hfixed : rotate a = a) (hsix : mu a = 6) :
    (relativeCharacter j hj hdouble (sphereRootCharacter lambda) a).toMul =
      ∏ i, lambda i := by
  change (∏ i, lambda i ^ doubleLift j hj hdouble a i) = _
  rw [cyclic_maslov_six_doubleLift j hj hdouble rotate hrotate mu hmu a hfixed hsix]
  simp

end CyclicFilling

end JainFirst.Pairwise.CanonicalDoubleWeights
