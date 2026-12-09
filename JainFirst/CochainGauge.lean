module

public import JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# Cochain gauge of weighted counts

Rescale every generator `g` by a unit `u g`. The gauged counts are
`c'(x₀,…,xₙ₋₁; z) = u z · c(x₀,…,xₙ₋₁; z) · (∏ᵢ u xᵢ)⁻¹`.
This is the effect of changing weights by a coboundary: a configuration from inputs `xᵢ` to
output `z` gets the factor `u(x_out) · u(x_in)⁻¹`. The factor is multiplicative under gluing,
because the intermediate generator of a broken configuration cancels.

* The boundary identity, the parity condition and zero curvature transfer in both directions.
* Diagonal rescaling of the free modules intertwines all operations of the two families, so it
  is a strict isomorphism of the curved A∞ structures. In particular it intertwines the
  differential and the binary product.
* For class-refined mod-two counts, two weight evaluations that differ on every contributing
  class by such a coboundary give gauge-equivalent weighted counts.

Nothing here uses the characteristic, except the specialization from mod-two class counts.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst

universe u v w

namespace AInfinityBlock

variable {n : ℕ}

/-- Inner inputs and the replaced tuple together use every input once, and the
replacement once. -/
theorem prod_innerInputs_mul_prod_replaceInputs {M : Type*} [CommMonoid M]
    (b : AInfinityBlock n) (x : Fin n → M) (y : M) :
    (∏ i, b.innerInputs x i) * ∏ i, b.replaceInputs x y i = y * ∏ i, x i := by
  have hx : ∏ i, x i = (∏ j : Fin b.start, x (b.inputIndex (.inl j))) *
      ((∏ j : Fin b.length, x (b.inputIndex (.inr (.inl j)))) *
        ∏ j : Fin b.tail, x (b.inputIndex (.inr (.inr j)))) := by
    rw [← b.inputIndex.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hin : ∏ i, b.innerInputs x i = ∏ j : Fin b.length, x (b.inputIndex (.inr (.inl j))) :=
    Finset.prod_congr rfl fun i _ ↦ innerInputs_eq b x i
  have hrep : ∏ i, b.replaceInputs x y i =
      (∏ j : Fin b.start, x (b.inputIndex (.inl j))) *
        (y * ∏ j : Fin b.tail, x (b.inputIndex (.inr (.inr j)))) := by
    simp_rw [replaceInputs_eq]
    rw [(Fin.oneSlotEquiv b.start b.tail).symm.prod_comp
      (Sum.elim (fun j ↦ x (b.inputIndex (.inl j)))
        (Sum.elim (fun _ ↦ y) (fun j ↦ x (b.inputIndex (.inr (.inr j)))))),
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp
  rw [hx, hin, hrep]
  ac_rfl

end AInfinityBlock

namespace FloerCountData

variable {O : Type u} {G : O → O → Type v} {R : Type w} [CommRing R]

omit [CommRing R] in
/-- Two count families with the same coefficients are equal. -/
theorem ext_coeff {c d : FloerCountData R O G}
    (h : ∀ n X x z, c.coeff n X x z = d.coeff n X x z) : c = d := by
  cases c
  cases d
  congr
  funext n X x z
  exact h n X x z

variable (c : FloerCountData R O G) (u : ∀ X Y, G X Y → Rˣ)

/-- The counts after rescaling every generator `g` by the unit `u g`. -/
def gauge : FloerCountData R O G where
  coeff n X x z := (u _ _ z : R) * c.coeff n X x z * ↑(∏ i, u _ _ (x i))⁻¹

theorem gauge_coeff {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) (z : G (X 0) (X (Fin.last n))) :
    (c.gauge u).coeff n X x z = (u _ _ z : R) * c.coeff n X x z * ↑(∏ i, u _ _ (x i))⁻¹ :=
  rfl

/-- A gauged coefficient vanishes exactly when the original one does. -/
theorem gauge_coeff_eq_zero_iff {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) (z : G (X 0) (X (Fin.last n))) :
    (c.gauge u).coeff n X x z = 0 ↔ c.coeff n X x z = 0 := by
  rw [gauge_coeff, Units.mul_left_eq_zero, Units.mul_right_eq_zero]

/-- Gauging by the inverse units undoes the gauge. -/
theorem gauge_gauge_inv : (c.gauge u).gauge (fun X Y g ↦ (u X Y g)⁻¹) = c := by
  apply ext_coeff
  intro n X x z
  simp only [gauge_coeff]
  have h1 : ((u _ _ z)⁻¹ : Rˣ) * u _ _ z = 1 := inv_mul_cancel _
  have h2 : (∏ i, u _ _ (x i))⁻¹ * (∏ i, (u _ _ (x i))⁻¹)⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib, inv_inv, inv_mul_cancel]
  calc ((u _ _ z)⁻¹ : Rˣ) * ((u _ _ z : R) * c.coeff n X x z * ↑(∏ i, u _ _ (x i))⁻¹) *
        ↑(∏ i, (u _ _ (x i))⁻¹)⁻¹
      = ↑(((u _ _ z)⁻¹ : Rˣ) * u _ _ z) * c.coeff n X x z *
          ↑((∏ i, u _ _ (x i))⁻¹ * (∏ i, (u _ _ (x i))⁻¹)⁻¹) := by
        simp only [Units.val_mul]
        ring
    _ = c.coeff n X x z := by rw [h1, h2, Units.val_one, one_mul, mul_one]

/-- The gauged family respects the parity condition exactly when the original does. -/
theorem gauge_respectsParity_iff (degree : ∀ X Y, G X Y → ZMod 2) :
    (c.gauge u).RespectsParity degree ↔ c.RespectsParity degree := by
  constructor
  · intro h n X x z hz
    exact h n X x z ((c.gauge_coeff_eq_zero_iff u X x z).not.mpr hz)
  · intro h n X x z hz
    exact h n X x z ((c.gauge_coeff_eq_zero_iff u X x z).not.mp hz)

section Finite

variable [∀ X Y, Fintype (G X Y)]

/-- The boundary expression of the gauged family is the gauged boundary expression: the
intermediate generator of each broken configuration cancels. -/
theorem gauge_quadraticCoefficient {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) (z : G (X 0) (X (Fin.last n))) :
    (c.gauge u).quadraticCoefficient X x z =
      (u _ _ z : R) * c.quadraticCoefficient X x z * ↑(∏ i, u _ _ (x i))⁻¹ := by
  simp only [quadraticCoefficient, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [gauge_coeff]
  let v : Fin n → Rˣ := fun i ↦ u _ _ (x i)
  have hin : (∏ i, u _ _ (b.innerTuple X x i)) = ∏ i, b.innerInputs v i :=
    congrArg (fun f ↦ ∏ i, f i) (b.map_innerTuple X u x)
  have hrep : (∏ i, u _ _ (b.replaceTuple X x y i)) =
      ∏ i, b.replaceInputs v (u _ _ y) i :=
    congrArg (fun f ↦ ∏ i, f i) (b.map_replaceTuple X u x y)
  have hout : u _ _ (b.outerOutput X z) = u _ _ z := b.map_outerOutput X u z
  have hprod := b.prod_innerInputs_mul_prod_replaceInputs v (u _ _ y)
  rw [hin, hrep, hout]
  have key : ((u _ _ y : Rˣ) : R) * ↑(∏ i, b.innerInputs v i)⁻¹ *
      ↑(∏ i, b.replaceInputs v (u _ _ y) i)⁻¹ = ↑(∏ i, v i)⁻¹ := by
    rw [← Units.val_mul, ← Units.val_mul, mul_assoc, ← mul_inv, hprod, mul_inv, ← mul_assoc,
      mul_inv_cancel, one_mul]
  calc (u _ _ y : R) * c.coeff b.length (b.innerPath X) (b.innerTuple X x) y *
        ↑(∏ i, b.innerInputs v i)⁻¹ *
        ((u _ _ z : R) * c.coeff b.outerArity (b.outerPath X) (b.replaceTuple X x y)
          (b.outerOutput X z) * ↑(∏ i, b.replaceInputs v (u _ _ y) i)⁻¹)
      = (u _ _ z : R) * (c.coeff b.length (b.innerPath X) (b.innerTuple X x) y *
          c.coeff b.outerArity (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z)) *
          (((u _ _ y : Rˣ) : R) * ↑(∏ i, b.innerInputs v i)⁻¹ *
            ↑(∏ i, b.replaceInputs v (u _ _ y) i)⁻¹) := by ring
    _ = _ := by rw [key]

/-- The boundary identity holds for the gauged family exactly when it holds originally. -/
theorem gauge_boundaryIdentity_iff :
    (c.gauge u).BoundaryIdentity ↔ c.BoundaryIdentity := by
  constructor
  · intro h n X x z
    have h' := h n X x z
    rw [gauge_quadraticCoefficient, Units.mul_left_eq_zero, Units.mul_right_eq_zero] at h'
    exact h'
  · intro h n X x z
    rw [gauge_quadraticCoefficient, h n X x z, mul_zero, zero_mul]

/-- Rescale a cochain coordinatewise by units. -/
def rescale {I : Type*} [Fintype I] (w : I → Rˣ) : (I →₀ R) ≃ₗ[R] (I →₀ R) where
  toFun f := Finsupp.equivFunOnFinite.symm fun g ↦ (w g : R) * f g
  invFun f := Finsupp.equivFunOnFinite.symm fun g ↦ ((w g)⁻¹ : Rˣ) * f g
  map_add' f f' := by
    ext g
    simp [mul_add]
  map_smul' r f := by
    ext g
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
  left_inv f := by
    ext g
    simp [← mul_assoc]
  right_inv f := by
    ext g
    simp [← mul_assoc]

@[simp]
theorem rescale_apply {I : Type*} [Fintype I] (w : I → Rˣ) (f : I →₀ R) (g : I) :
    rescale w f g = (w g : R) * f g := by
  simp [rescale]

/-- Diagonal rescaling intertwines the original and the gauged operations in every arity:
it is a strict isomorphism of the operation families. -/
theorem gauge_operations_rescale (degree : ∀ X Y, G X Y → ZMod 2) {n : ℕ}
    (X : Fin (n + 1) → O) (a : ∀ i : Fin n, G (X i.castSucc) (X i.succ) →₀ R) :
    (c.gauge u).operations degree n X (fun i ↦ rescale (u _ _) (a i)) =
      rescale (u _ _) (c.operations degree n X a) := by
  classical
  rw [operations_apply, operations_apply]
  refine Finsupp.ext fun z ↦ ?_
  rw [rescale_apply]
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    generatorValue_apply, gauge_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp : ∏ i, rescale (u _ _) (a i) (x i) =
      ↑(∏ i, u _ _ (x i)) * ∏ i, a i (x i) := by
    simp only [rescale_apply]
    rw [Finset.prod_mul_distrib, Units.coe_prod]
  rw [hp]
  have hu : ((∏ i, u _ _ (x i) : Rˣ) : R) * ↑(∏ i, u _ _ (x i))⁻¹ = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc ↑(∏ i, u _ _ (x i)) * (∏ i, a i (x i)) *
        ((u _ _ z : R) * c.coeff n X x z * ↑(∏ i, u _ _ (x i))⁻¹)
      = (↑(∏ i, u _ _ (x i)) * ↑(∏ i, u _ _ (x i))⁻¹) *
          ((u _ _ z : R) * ((∏ i, a i (x i)) * c.coeff n X x z)) := by ring
    _ = _ := by rw [hu, one_mul]

/-- Rescaling intertwines the differentials. -/
theorem gauge_differential_rescale (degree : ∀ X Y, G X Y → ZMod 2) (X Y : O)
    (f : G X Y →₀ R) :
    ((c.gauge u).operations degree).differential X Y (rescale (u X Y) f) =
      rescale (u X Y) (((c.operations degree).differential X Y) f) := by
  have h := c.gauge_operations_rescale u degree ![X, Y]
    (Fin.snoc (fun i ↦ i.elim0) f : ∀ i : Fin 1, G (![X, Y] i.castSucc) (![X, Y] i.succ) →₀ R)
  have ha : (fun i : Fin 1 ↦ rescale (u _ _)
      ((Fin.snoc (fun i ↦ i.elim0) f :
        ∀ i : Fin 1, G (![X, Y] i.castSucc) (![X, Y] i.succ) →₀ R) i)) =
      (Fin.snoc (fun i ↦ i.elim0) (rescale (u X Y) f) :
        ∀ i : Fin 1, G (![X, Y] i.castSucc) (![X, Y] i.succ) →₀ R) := by
    funext i
    fin_cases i
    rfl
  rw [ha] at h
  exact h

/-- Rescaling intertwines the binary products. -/
theorem gauge_comp_rescale (degree : ∀ X Y, G X Y → ZMod 2) (X Y Z : O)
    (f : G X Y →₀ R) (g : G Y Z →₀ R) :
    ((c.gauge u).operations degree).comp X Y Z (rescale (u X Y) f) (rescale (u Y Z) g) =
      rescale (u X Z) (((c.operations degree).comp X Y Z) f g) := by
  have h := c.gauge_operations_rescale u degree ![X, Y, Z]
    (Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g) :
      ∀ i : Fin 2, G (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) →₀ R)
  have ha : (fun i : Fin 2 ↦ rescale (u _ _)
      ((Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g) :
        ∀ i : Fin 2, G (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) →₀ R) i)) =
      (Fin.cons (rescale (u X Y) f) (Fin.snoc (fun i ↦ i.elim0) (rescale (u Y Z) g)) :
        ∀ i : Fin 2, G (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) →₀ R) := by
    funext i
    fin_cases i <;> rfl
  rw [ha] at h
  exact h

/-- Rescaling sends the curvature to the gauged curvature. -/
theorem gauge_curvature (degree : ∀ X Y, G X Y → ZMod 2) (X : O) :
    ((c.gauge u).operations degree).curvature X =
      rescale (u X X) ((c.operations degree).curvature X) := by
  have h := c.gauge_operations_rescale u degree ![X]
    (fun i ↦ i.elim0 : ∀ i : Fin 0, G (![X] i.castSucc) (![X] i.succ) →₀ R)
  have ha : (fun i : Fin 0 ↦ rescale (u _ _)
      ((fun i ↦ i.elim0 : ∀ i : Fin 0, G (![X] i.castSucc) (![X] i.succ) →₀ R) i)) =
      (fun i ↦ i.elim0) := funext fun i ↦ i.elim0
  rw [ha] at h
  exact h

end Finite

section Weights

variable {K : Type*} [Field K] [CharP K 2] {Λ : Type*} [AddCommMonoid Λ]

/-- Cochain-gauge lemma. Suppose two weight evaluations on relative classes differ, on every
class contributing to a count from inputs `x` to output `z`, by the coboundary factor
`u z · (∏ u xᵢ)⁻¹`. Then the two weighted count families are gauge equivalent. -/
theorem map_weightSpecialization_eq_gauge
    (counts : FloerCountData (AddMonoidAlgebra (ZMod 2) Λ) O G)
    (w w' : Λ →+ Additive Kˣ) (u : ∀ X Y, G X Y → Kˣ)
    (h : ∀ (n : ℕ) (X : Fin (n + 1) → O) (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ))
      (z : G (X 0) (X (Fin.last n))) (B : Λ), (counts.coeff n X x z).coeff B ≠ 0 →
        Additive.toMul (w' B) = u _ _ z * Additive.toMul (w B) * (∏ i, u _ _ (x i))⁻¹) :
    counts.map (weightSpecialization w') = (counts.map (weightSpecialization w)).gauge u := by
  apply ext_coeff
  intro n X x z
  simp only [gauge_coeff, map, weightSpecialization_apply, Finsupp.sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [h n X x z B (Finsupp.mem_support_iff.mp hB), Units.val_mul, Units.val_mul]
  ring

end Weights

end FloerCountData

end JainFirst
