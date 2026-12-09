module

public import JainFirst.Floer.ModuliCount
public import JainFirst.FloerTensor

/-!
# Class-refined counts and the split differential

The discrete rigid-strip model is the disjoint union of a rigid strip in one factor
and an equality of chords in the other. The equality is essential: the inactive strip
is the stationary chord, not an independently counted rigid strip. Its class is zero
and its character weight is one.

All counting identities below are unconditional identities for this explicit model.
`weightedCount_of_equiv` transfers them to another finite moduli space only when an
explicit, class-preserving equivalence is supplied. Constructing that equivalence for
the geometric isolated-point moduli remains an analytic obligation.
-/

@[expose] public noncomputable section

open scoped BigOperators TensorProduct Classical

namespace JainFirst.Floer.SplitProduct

variable {G H Λ Γ : Type*}

/-- Rigid split strips: one rigid factor and one stationary chord, including its endpoint
equality. Both-moving and both-stationary configurations are absent. -/
def RigidPair (A : G → G → Type*) (B : H → H → Type*) (x y : G × H) :=
  (A x.1 y.1 × PLift (x.2 = y.2)) ⊕ (PLift (x.1 = y.1) × B x.2 y.2)

/-- The rigid split space is finite when the two possible active fibres are finite. -/
instance {A : G → G → Type*} {B : H → H → Type*} {x y : G × H}
    [Finite (A x.1 y.1)] [Finite (B x.2 y.2)] : Finite (RigidPair A B x y) := by
  unfold RigidPair
  infer_instance

/-- The factor classes of a rigid split strip, with zero in the inactive factor. -/
def rigidClass [Zero Λ] [Zero Γ] {A : G → G → Type*} {B : H → H → Type*}
    (a : ∀ x y, A x y → Λ) (b : ∀ x y, B x y → Γ) {x y : G × H} :
    RigidPair A B x y → Λ × Γ
  | .inl u => (a _ _ u.1, 0)
  | .inr v => (0, b _ _ v.2)

/-- The character of a product class, defined before any coefficient specialization. -/
def productCharacter {K : Type*} [CommGroup K] [AddMonoid Λ] [AddMonoid Γ]
    (a : Λ →+ Additive K) (b : Γ →+ Additive K) : Λ × Γ →+ Additive K :=
  a.comp (AddMonoidHom.fst Λ Γ) + b.comp (AddMonoidHom.snd Λ Γ)

/-- Evaluation on paired classes multiplies the factor character evaluations. -/
@[simp]
theorem productCharacter_apply {K : Type*} [CommGroup K] [AddMonoid Λ] [AddMonoid Γ]
    (a : Λ →+ Additive K) (b : Γ →+ Additive K) (u : Λ) (v : Γ) :
    (productCharacter a b (u, v)).toMul = (a u).toMul * (b v).toMul := rfl

/-- A stationary factor contributes the unit weight. -/
@[simp]
theorem productCharacter_left {K : Type*} [CommGroup K] [AddMonoid Λ] [AddMonoid Γ]
    (a : Λ →+ Additive K) (b : Γ →+ Additive K) (u : Λ) :
    (productCharacter a b (u, 0)).toMul = (a u).toMul := by
  simp

/-- The same unit-weight statement for a stationary first factor. -/
@[simp]
theorem productCharacter_right {K : Type*} [CommGroup K] [AddMonoid Λ] [AddMonoid Γ]
    (a : Λ →+ Additive K) (b : Γ →+ Additive K) (v : Γ) :
    (productCharacter a b (0, v)).toMul = (b v).toMul := by
  simp

/-- For a class assembled by the two factor insertions, any additive character is
multiplicative. No false decomposition of relative homology is assumed. -/
theorem inserted_weight {K Δ : Type*} [CommGroup K]
    [AddMonoid Λ] [AddMonoid Γ] [AddMonoid Δ]
    (w : Δ →+ Additive K) (i : Λ →+ Δ) (j : Γ →+ Δ) (u : Λ) (v : Γ) :
    (w (i u + j v)).toMul = ((w.comp i) u).toMul * ((w.comp j) v).toMul := by
  rw [map_add]
  rfl

section Counts

variable {R : Type*} [AddCommMonoid R]

/-- A finite weighted moduli count, retaining the class map as a separate argument. -/
def weightedCount {S : Type*} [Finite S] (c : S → Λ) (w : Λ → R) : R :=
  let := Fintype.ofFinite S
  ∑ u : S, w (c u)

private theorem weightedCount_eq_sum {S : Type*} [Fintype S] (c : S → Λ) (w : Λ → R) :
    weightedCount c w = ∑ u : S, w (c u) := by
  unfold weightedCount
  apply Finset.sum_congr
  · ext u
    simp only [Finset.mem_univ]
  · intro u _
    rfl

/-- A class-preserving equivalence preserves every weighted count. -/
theorem weightedCount_of_equiv {S T : Type*} [Finite S] [Finite T]
    (c : S → Λ) (d : T → Λ) (e : S ≃ T) (hc : ∀ u, c u = d (e u)) (w : Λ → R) :
    weightedCount c w = weightedCount d w := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  simp only [weightedCount, hc]
  exact e.sum_comp (fun v ↦ w (d v))

/-- Counting rigid split strips gives the two factor coefficients with identity entries
in the inactive factor. This is valid before imposing characteristic two. -/
theorem weightedCount_rigidPair [Zero Λ] [Zero Γ]
    {A : G → G → Type*} {B : H → H → Type*}
    (a : ∀ x y, A x y → Λ) (b : ∀ x y, B x y → Γ)
    (w : Λ × Γ → R) (x y : G × H)
    [Finite (A x.1 y.1)] [Finite (B x.2 y.2)] :
    weightedCount (rigidClass a b (x := x) (y := y)) w =
      (if x.2 = y.2 then weightedCount (a x.1 y.1) (fun u ↦ w (u, 0)) else 0) +
      (if x.1 = y.1 then weightedCount (b x.2 y.2) (fun v ↦ w (0, v)) else 0) := by
  classical
  let := Fintype.ofFinite (A x.1 y.1)
  let := Fintype.ofFinite (B x.2 y.2)
  let : Fintype (RigidPair A B x y) := by unfold RigidPair; infer_instance
  rw [weightedCount_eq_sum]
  change (∑ u : (A x.1 y.1 × PLift (x.2 = y.2)) ⊕
      (PLift (x.1 = y.1) × B x.2 y.2), w (rigidClass a b u)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [rigidClass]
  by_cases h : x.2 = y.2 <;> by_cases k : x.1 = y.1 <;>
    simp [h, k, weightedCount_eq_sum]

/-- The same split identity class by class, with the coefficient ring taken to be the
free class-labelled module. Specialization may therefore be postponed. -/
theorem classCount_rigidPair [Zero Λ] [Zero Γ]
    {A : G → G → Type*} {B : H → H → Type*}
    (a : ∀ x y, A x y → Λ) (b : ∀ x y, B x y → Γ) (x y : G × H)
    [Finite (A x.1 y.1)] [Finite (B x.2 y.2)] :
    modTwoClassCount (rigidClass a b (x := x) (y := y)) =
      (if x.2 = y.2 then modTwoClassCount (fun u ↦ (a x.1 y.1 u, (0 : Γ))) else 0) +
      (if x.1 = y.1 then modTwoClassCount (fun v ↦ ((0 : Λ), b x.2 y.2 v)) else 0) := by
  exact weightedCount_rigidPair a b
    (fun c ↦ AddMonoidAlgebra.single c (1 : ZMod 2)) x y

end Counts

section Differential

variable {K : Type*} [CommRing K] [Fintype G] [Fintype H]

/-- Linear extension of a coefficient table to the free module on generators. -/
def countDifferential (c : G → G → K) : (G →₀ K) →ₗ[K] (G →₀ K) :=
  Finsupp.linearCombination K (fun x ↦ ∑ y, c x y • Finsupp.single y 1)

/-- On a generator the differential has exactly the given coefficients. -/
@[simp]
theorem countDifferential_single (c : G → G → K) (x y : G) :
    countDifferential c (Finsupp.single x 1) y = c x y := by
  classical
  simp [countDifferential, Finsupp.single_apply]

/-- Renaming the actual generators conjugates the count differential by the induced
free-module equivalence. -/
theorem countDifferential_rename {G' : Type*} [Fintype G'] (e : G ≃ G')
    (c : G → G → K) :
    (countDifferential (fun x y ↦ c (e.symm x) (e.symm y))).comp
        (Finsupp.domLCongr e).toLinearMap =
      (Finsupp.domLCongr e).toLinearMap.comp (countDifferential c) := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  apply Finsupp.ext
  intro y
  simp [LinearMap.comp_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr, Finsupp.equivMapDomain_apply]

/-- The coefficient table arising from the two choices of the active factor. -/
def splitCoefficient (a : G → G → K) (b : H → H → K) (x y : G × H) : K :=
  a x.1 y.1 * Finsupp.single x.2 1 y.2 + Finsupp.single x.1 1 y.1 * b x.2 y.2

/-- Specialize a unit-valued character to the coefficient ring. -/
def characterValue [AddMonoid Λ] (w : Λ →+ Additive Kˣ) (c : Λ) : K :=
  ↑((w c).toMul)

/-- Specialization preserves the multiplicativity of a product character. -/
@[simp]
theorem characterValue_product [AddMonoid Λ] [AddMonoid Γ]
    (a : Λ →+ Additive Kˣ) (b : Γ →+ Additive Kˣ) (u : Λ) (v : Γ) :
    characterValue (productCharacter a b) (u, v) = characterValue a u * characterValue b v :=
  rfl

/-- The stationary class has specialized weight one. -/
@[simp]
theorem characterValue_zero [AddMonoid Λ] (w : Λ →+ Additive Kˣ) :
    characterValue w 0 = 1 := by simp [characterValue]

omit [Fintype G] [Fintype H] in
/-- The weighted count of the explicit split model is the split coefficient table. -/
theorem weightedCount_character [AddMonoid Λ] [AddMonoid Γ]
    {A : G → G → Type*} {B : H → H → Type*}
    (a : ∀ x y, A x y → Λ) (b : ∀ x y, B x y → Γ)
    (wa : Λ →+ Additive Kˣ) (wb : Γ →+ Additive Kˣ) (x y : G × H)
    [∀ s t, Finite (A s t)] [∀ s t, Finite (B s t)] :
    weightedCount (rigidClass a b (x := x) (y := y))
        (characterValue (productCharacter wa wb)) =
      splitCoefficient (fun s t ↦ weightedCount (a s t) (characterValue wa))
        (fun s t ↦ weightedCount (b s t) (characterValue wb)) x y := by
  rw [weightedCount_rigidPair]
  simp only [characterValue_product, characterValue_zero, mul_one, one_mul]
  by_cases h : x.2 = y.2 <;> by_cases k : x.1 = y.1 <;>
    simp [splitCoefficient, h, k]

/-- Splitting the finite counts supplies precisely the tensor differential under the
canonical free-module generator equivalence. There are no signs in this formula. -/
theorem countDifferential_tensor (a : G → G → K) (b : H → H → K) :
    (countDifferential (splitCoefficient a b)).comp
        (finsuppTensorFinsupp' K G H).toLinearMap =
      (finsuppTensorFinsupp' K G H).toLinearMap.comp
        (JainFirst.splitDifferential (countDifferential a) (countDifferential b)) := by
  have hbase (g : G) (h : H) :
      (countDifferential (splitCoefficient a b)).comp
          (finsuppTensorFinsupp' K G H).toLinearMap
          (Finsupp.single g 1 ⊗ₜ[K] Finsupp.single h 1) =
        (finsuppTensorFinsupp' K G H).toLinearMap.comp
          (JainFirst.splitDifferential (countDifferential a) (countDifferential b))
          (Finsupp.single g 1 ⊗ₜ[K] Finsupp.single h 1) := by
    apply Finsupp.ext
    rintro ⟨g', h'⟩
    change countDifferential (splitCoefficient a b)
        (finsuppTensorFinsupp' K G H (Finsupp.single g 1 ⊗ₜ[K] Finsupp.single h 1))
          (g', h') =
      finsuppTensorFinsupp' K G H
        (JainFirst.splitDifferential (countDifferential a) (countDifferential b)
          (Finsupp.single g 1 ⊗ₜ[K] Finsupp.single h 1)) (g', h')
    rw [finsuppTensorFinsupp'_single_tmul_single, mul_one, countDifferential_single,
      JainFirst.splitDifferential_coefficient]
    simp only [splitCoefficient, countDifferential_single]
  apply TensorProduct.ext'
  intro x y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | single g r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | single h s =>
      have hx : Finsupp.single g r = r • Finsupp.single g (1 : K) := by simp
      have hy : Finsupp.single h s = s • Finsupp.single h (1 : K) := by simp
      rw [hx, hy, TensorProduct.smul_tmul_smul]
      simp only [map_smul, hbase]

/-- A coefficient identity on paired generators suffices for the full tensor identity. -/
theorem differential_tensor_of_coefficients (a : G → G → K) (b : H → H → K)
    (p : G × H → G × H → K) (hp : ∀ x y, p x y = splitCoefficient a b x y) :
    (countDifferential p).comp (finsuppTensorFinsupp' K G H).toLinearMap =
      (finsuppTensorFinsupp' K G H).toLinearMap.comp
        (JainFirst.splitDifferential (countDifferential a) (countDifferential b)) := by
  have : p = splitCoefficient a b := funext fun x ↦ funext (hp x)
  rw [this]
  exact countDifferential_tensor a b

/-- In characteristic two, square-zero factor count differentials give a square-zero
product count differential. The cross terms cancel by the existing tensor theorem. -/
theorem countDifferential_split_sq_zero [CharP K 2]
    (a : G → G → K) (b : H → H → K)
    (ha : (countDifferential a).comp (countDifferential a) = 0)
    (hb : (countDifferential b).comp (countDifferential b) = 0) :
    (countDifferential (splitCoefficient a b)).comp
      (countDifferential (splitCoefficient a b)) = 0 := by
  let e := finsuppTensorFinsupp' K G H
  let d := JainFirst.splitDifferential (countDifferential a) (countDifferential b)
  have he (t : (G →₀ K) ⊗[K] (H →₀ K)) :
      countDifferential (splitCoefficient a b) (e t) = e (d t) :=
    LinearMap.congr_fun (countDifferential_tensor a b) t
  have hd (t : (G →₀ K) ⊗[K] (H →₀ K)) : d (d t) = 0 :=
    LinearMap.congr_fun (JainFirst.splitDifferential_sq_zero
      (countDifferential a) (countDifferential b) ha hb) t
  apply LinearMap.ext
  intro z
  obtain ⟨t, rfl⟩ := e.surjective z
  change countDifferential (splitCoefficient a b)
    (countDifferential (splitCoefficient a b) (e t)) = 0
  rw [he, he, hd, map_zero]

/-- Corrected product differential theorem at the count level. The open geometric input
is the displayed class-preserving equivalence of rigid moduli, not an equation between
arbitrary differentials. All weights are specialized only after the class comparison. -/
theorem differential_tensor_of_rigidEquiv [AddMonoid Λ] [AddMonoid Γ]
    {A : G → G → Type*} {B : H → H → Type*} {P : G × H → G × H → Type*}
    [∀ x y, Finite (A x y)] [∀ x y, Finite (B x y)] [∀ x y, Finite (P x y)]
    (a : ∀ x y, A x y → Λ) (b : ∀ x y, B x y → Γ)
    (p : ∀ x y, P x y → Λ × Γ)
    (e : ∀ x y, P x y ≃ RigidPair A B x y)
    (hc : ∀ x y u, p x y u = rigidClass a b (e x y u))
    (wa : Λ →+ Additive Kˣ) (wb : Γ →+ Additive Kˣ) :
    (countDifferential (fun x y ↦
        weightedCount (p x y) (characterValue (productCharacter wa wb)))).comp
        (finsuppTensorFinsupp' K G H).toLinearMap =
      (finsuppTensorFinsupp' K G H).toLinearMap.comp
        (JainFirst.splitDifferential
          (countDifferential (fun x y ↦ weightedCount (a x y) (characterValue wa)))
          (countDifferential (fun x y ↦ weightedCount (b x y) (characterValue wb)))) := by
  apply differential_tensor_of_coefficients
  intro x y
  rw [weightedCount_of_equiv (p x y) (rigidClass a b) (e x y) (hc x y)]
  exact weightedCount_character a b wa wb x y

omit [Fintype G] [Fintype H] in
/-- Odd factor coefficient tables have odd split coefficients for the sum parity. -/
theorem splitCoefficient_parity (a : G → G → K) (b : H → H → K)
    (g : G → ZMod 2) (h : H → ZMod 2)
    (ha : ∀ x y, a x y ≠ 0 → g y = g x + 1)
    (hb : ∀ x y, b x y ≠ 0 → h y = h x + 1)
    (x y : G × H) (hp : splitCoefficient a b x y ≠ 0) :
    g y.1 + h y.2 = (g x.1 + h x.2) + 1 := by
  classical
  by_cases hxy : x.2 = y.2
  · by_cases hfirst : a x.1 y.1 = 0
    · have hfst : x.1 = y.1 := by
        by_contra hn
        simp [splitCoefficient, hfirst, Finsupp.single_apply, hn] at hp
      have hb' : b x.2 y.2 ≠ 0 := by
        intro hz
        simp [splitCoefficient, hfirst, hz] at hp
      rw [← hfst, hb _ _ hb']
      abel
    · rw [ha _ _ hfirst, ← hxy]
      abel
  · have hfst : x.1 = y.1 := by
      by_contra hn
      simp [splitCoefficient, hxy, hn] at hp
    have hb' : b x.2 y.2 ≠ 0 := by
      intro hz
      simp [splitCoefficient, Finsupp.single_apply, hxy, hz] at hp
    rw [← hfst, hb _ _ hb']
    abel

end Differential

end JainFirst.Floer.SplitProduct
