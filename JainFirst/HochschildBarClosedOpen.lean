module

public import JainFirst.ClosedOpenGeneration
public import JainFirst.HochschildBarGrading
-- The differential, nullary component, and complex of the bar presentation.
import all JainFirst.ParityHochschild
-- The letter maps of the bar construction and the suspended parity of a tuple.
import all JainFirst.HochschildBarCoderivation
import all JainFirst.HochschildBarGrading

/-!
# The length-zero projection of Hochschild cochains

For an uncurved parity A∞ category, the length-zero Taylor coefficient of a parity Hochschild
cochain of the endomorphism algebra at `X` is an element of `Hom(X, X)` of the same parity. It
intertwines the Hochschild differential `f ↦ b f + f b` with `m₁`. Hence it is a chain map from
the Hochschild complex to the parity complex `(Hom(X, X), m₁)`, and it induces the map
`CO⁰` on cohomology through which the closed–open map is evaluated at the length-zero level.

A strict unit `e` at `X` gives a Hochschild cocycle `u` of degree zero, the coderivation that
inserts `e` at every position. In characteristic two the arity-two unit laws make the two
insertions into a single letter cancel. The length-zero coefficient of `u` is `e`. Therefore
the length-zero projection sends the class of `u` to the class of `e`. This is the algebraic
part of the unit hypothesis of `JainFirst.splitGenerator_of_cardy`: once the closed–open map
sends the quantum unit to the class of `u`, the length-zero closed–open map is unital.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct BigOperators

namespace JainFirst.HochschildBar

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-! ### Length-zero coefficients and parities -/

/-- The length-zero coefficient of a parity Hochschild cochain is the letter component of its
value on the empty word. -/
theorem nullaryComponent_eq {G : InternalGrading K (TensorWords K A) (ZMod 2)} {p : ZMod 2}
    (f : ParityHochschild.cochains (TensorWords.deconcatenation K A) G p) :
    ParityHochschild.nullaryComponent f = wordLetter (f.val 1) := by
  rfl

/-- The unary operation of a bar differential is its letter component on single letters. -/
theorem unaryOperation_eq (b : Module.End K (TensorWords K A)) (a : A) :
    ParityHochschild.unaryOperation b a = wordLetter (b (letterWord a)) := by
  rfl

private theorem zmod_two_cases' (q : ZMod 2) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ q, f q = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

variable (G : InternalGrading K A (ZMod 2))

/-- The projector of the suspended parity grading on a single letter keeps its odd part. -/
theorem evenProj_letterWord (a : A) :
    evenProj G (letterWord a) = letterWord (pieceProj G 1 a) := by
  have hsplit : letterWord (K := K) a =
      letterWord (pieceProj G 0 a) + letterWord (pieceProj G 1 a) := by
    rw [← map_add, ← sum_zmod_two (fun q ↦ pieceProj G q a), sum_pieceProj]
  have h (q : ZMod 2) : evenProj G (letterWord (pieceProj G q a)) =
      if q = 1 then letterWord (pieceProj G q a) else 0 := by
    rw [letterWord_apply', evenProj_homogeneous G _ (fun _ ↦ q) fun _ ↦ pieceProj_mem G q a]
    have hs : suspDeg (fun _ : Fin 1 ↦ q) = q + 1 := by simp [suspDeg]
    rw [hs]
    rcases zmod_two_cases' q with rfl | rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · rw [ite_eq_left (by decide), ite_eq_left rfl]
  rw [hsplit, map_add, h, h, ite_eq_right (by decide), ite_eq_left rfl, zero_add]

variable {G}

/-- A letter in the suspended piece `r` is an element of parity `r + 1`. -/
theorem mem_piece_of_letterWord_mem {a : A} {r : ZMod 2}
    (h : letterWord (K := K) a ∈ (wordGrading G).piece r) : a ∈ G.piece (r + 1) := by
  rw [mem_wordGrading_iff, evenProj_letterWord] at h
  have hinj : Function.Injective (letterWord (K := K) (A := A)) :=
    fun x y hxy ↦ by simpa using congrArg wordLetter hxy
  rcases zmod_two_cases' r with rfl | rfl
  · rw [ite_eq_left rfl] at h
    rw [show (0 : ZMod 2) + 1 = 1 by decide, ← hinj h]
    exact pieceProj_mem G 1 a
  · rw [ite_eq_right (by decide), ← map_zero letterWord] at h
    have h1 := hinj h
    rw [show (1 : ZMod 2) + 1 = 0 by decide, ← sum_pieceProj G a, sum_zmod_two]
    erw [h1, add_zero]
    exact pieceProj_mem G 0 a

/-- The empty word has suspended parity zero. -/
theorem one_mem_wordGrading : (1 : TensorWords K A) ∈ (wordGrading G).piece 0 := by
  rw [TensorWords.one_eq_of_zero]
  have h := of_tprod_mem_wordGrading G (fun i : Fin 0 ↦ (i.elim0 : A)) (fun i ↦ i.elim0)
    fun i ↦ i.elim0
  simpa [suspDeg] using h

/-- **Parity of the length-zero coefficient.** The length-zero coefficient of a Hochschild
cochain of degree `p` has parity `p`. -/
theorem nullaryComponent_mem {p : ZMod 2}
    (f : ParityHochschild.cochains (TensorWords.deconcatenation K A) (wordGrading G) p) :
    ParityHochschild.nullaryComponent f ∈ G.piece p := by
  have hf := (JainFirst.ParityHochschild.mem_cochains_iff _ _).mp f.property
  have h1 := hf.2 0 1 one_mem_wordGrading
  rw [← JainFirst.ParityHochschild.coderiv_empty_isLetter f.val hf.1] at h1
  change letterWord (wordLetter (f.val 1)) ∈ _ at h1
  have h2 := mem_piece_of_letterWord_mem (K := K) h1
  rw [nullaryComponent_eq]
  convert h2 using 2
  ring

/-! ### Cohomology classes of cocycles -/

section Classes

variable {R : Type*} [CommRing R]

/-- The cohomology class of a cocycle of a `ZMod 2`-indexed cochain complex of modules. -/
def cocycleClass (L : CochainComplex (ModuleCat R) (ZMod 2)) (i : ZMod 2) (x : L.X i)
    (hx : (L.d i (i + 1)).hom x = 0) : L.homology i :=
  (L.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (L.X i) x)) (i + 1)
    (CochainComplex.next (ZMod 2) i) (by ext; simp [hx]) ≫ L.homologyπ i).hom 1

/-- Equal cocycles have equal classes. -/
theorem cocycleClass_congr (L : CochainComplex (ModuleCat R) (ZMod 2)) (i : ZMod 2)
    {x y : L.X i} (hxy : x = y) (hx : (L.d i (i + 1)).hom x = 0)
    (hy : (L.d i (i + 1)).hom y = 0) : cocycleClass L i x hx = cocycleClass L i y hy := by
  subst hxy
  rfl

/-- Chain maps send the class of a cocycle to the class of its image. -/
theorem homologyMap_cocycleClass {L M : CochainComplex (ModuleCat R) (ZMod 2)} (φ : L ⟶ M)
    (i : ZMod 2) (x : L.X i) (hx : (L.d i (i + 1)).hom x = 0)
    (hy : (M.d i (i + 1)).hom ((φ.f i).hom x) = 0) :
    (HomologicalComplex.homologyMap φ i).hom (cocycleClass L i x hx) =
      cocycleClass M i ((φ.f i).hom x) hy := by
  unfold cocycleClass
  rw [← ModuleCat.comp_apply, Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  have hk : ModuleCat.ofHom (LinearMap.toSpanSingleton R (L.X i) x) ≫ φ.f i =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (M.X i) ((φ.f i).hom x)) := by
    ext
    simp
  have hc : ∀ (k k' : ModuleCat.of R R ⟶ M.X i) (h : k = k') hk hk',
      M.liftCycles k (i + 1) (CochainComplex.next (ZMod 2) i) hk =
        M.liftCycles k' (i + 1) (CochainComplex.next (ZMod 2) i) hk' := by
    intro k k' h _ _
    subst h
    rfl
  rw [hc _ _ hk]

end Classes

/-! ### The endomorphism complex and the length-zero chain map -/

section Category

universe u v

/- The scalars and the Hom modules share a universe, so that the Hochschild complex and the
endomorphism complex live in the same category of modules. -/
variable {R : Type v} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, v} R O} (C : AInfinityCategory Q) (X : O)

/-- The bar differential of an uncurved category annihilates the empty word. -/
theorem barCochain_one : (barCochain C.toCurvedAInfinityCategory X).val 1 = 0 := by
  rw [barCochain_val, barDifferential_endOperations_one, C.curvature_zero, map_zero]

/-- The unary operation of the bar differential is the differential `m₁`. -/
theorem unaryOperation_barCochain :
    ParityHochschild.unaryOperation (barCochain C.toCurvedAInfinityCategory X).val =
      C.m.differential X X := by
  ext a
  rw [unaryOperation_eq, barCochain_val, wordLetter_barDifferential_letterWord]

/-- **The length-zero projection is a chain map.** It intertwines the Hochschild differential
`f ↦ b f + f b` with the differential `m₁` of `Hom(X, X)`. -/
theorem nullaryComponent_hochschildDifferential {p : ZMod 2}
    (f : ParityHochschild.cochains (TensorWords.deconcatenation R (Q.hom X X))
      (wordGrading (Q.grading X X)) p) :
    ParityHochschild.nullaryComponent
        (ParityHochschild.differential (barCochain C.toCurvedAInfinityCategory X) p f) =
      C.m.differential X X (ParityHochschild.nullaryComponent f) := by
  rw [ParityHochschild.nullaryComponent_differential _ (barCochain_one C X),
    unaryOperation_barCochain]

/-- The differential `m₁` on the homogeneous piece of parity `p`. -/
def homDifferentialPiece (p : ZMod 2) :
    (Q.grading X X).piece p →ₗ[R] (Q.grading X X).piece (p + 1) :=
  (C.m.differential X X).restrict fun _ hf ↦
    C.toCurvedAInfinityCategory.differential_mem_grade X X hf

/-- The parity complex `(Hom(X, X), m₁)` of the endomorphism algebra. -/
def endComplex : CochainComplex (ModuleCat R) (ZMod 2) :=
  CochainComplex.of (fun p ↦ ModuleCat.of R ((Q.grading X X).piece p))
    (fun p ↦ ModuleCat.ofHom (homDifferentialPiece C X p)) fun p ↦ by
      ext f
      exact LinearMap.congr_fun (C.differential_sq X X) f.val

/-- The length-zero coefficient in parity `p`. -/
def nullaryPiece (p : ZMod 2) :
    ParityHochschild.cochains (TensorWords.deconcatenation R (Q.hom X X))
        (wordGrading (Q.grading X X)) p →ₗ[R] (Q.grading X X).piece p :=
  LinearMap.codRestrict _ ParityHochschild.nullaryComponent nullaryComponent_mem

/-- The length-zero projection as a morphism of parity cochain complexes. -/
def nullaryChainMap : hochschildComplex C.toCurvedAInfinityCategory X ⟶ endComplex C X :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom
      (X := (hochschildComplex C.toCurvedAInfinityCategory X).X p) (Y := (endComplex C X).X p)
      (nullaryPiece X p)) fun p ↦ by
    ext f
    simp only [endComplex, CochainComplex.of_d, hochschildComplex, ParityHochschild.complex]
    apply Subtype.ext
    change C.m.differential X X (ParityHochschild.nullaryComponent f) =
      ParityHochschild.nullaryComponent (ParityHochschild.differential _ p f)
    exact (nullaryComponent_hochschildDifferential C X f).symm

/-- The map `CO⁰` level: Hochschild cohomology to the cohomology of `(Hom(X, X), m₁)`. -/
def nullaryCohomologyMap (p : ZMod 2) :
    hochschildCohomology C.toCurvedAInfinityCategory X p ⟶ (endComplex C X).homology p :=
  HomologicalComplex.homologyMap (nullaryChainMap C X) p

/-! ### Strict units give unital length-zero projections -/

omit [CharP R 2] in
/-- The binary endomorphism operation is the composition. -/
theorem endOperations_two (m : Q.Operations) (t : Fin 2 → Q.hom X X) :
    endOperations m X 2 t = m.comp X X X (t 0) (t 1) := by
  apply Q.inclusion_injective X X
  have hY : (![X, X, X] : Fin 3 → O) = fun _ ↦ X := funext fun i ↦ by fin_cases i <;> rfl
  have h := m.extend_two X X X (t 0) (t 1)
  rw [hY, ParityLinearQuiver.Operations.extend_apply] at h
  rw [← h, endOperations_apply]
  congr 2
  funext i
  fin_cases i <;> simp

/-- A strict unit at `X`: a closed even endomorphism which is a two-sided identity for `m₂`
and makes every operation of arity at least three vanish. -/
structure StrictUnit where
  /-- The unit endomorphism. -/
  unit : Q.hom X X
  /-- The unit is even. -/
  even : unit ∈ (Q.grading X X).piece 0
  /-- The unit is closed. -/
  closed : C.m.differential X X unit = 0
  /-- The unit is a left identity for `m₂`. -/
  left (f : Q.hom X X) : C.m.comp X X X unit f = f
  /-- The unit is a right identity for `m₂`. -/
  right (f : Q.hom X X) : C.m.comp X X X f unit = f
  /-- Higher operations vanish when one input is the unit. -/
  higher (n : ℕ) (hn : 3 ≤ n) (x : Fin n → Q.hom X X) (i : Fin n) (hi : x i = unit) :
    C.m n (fun _ ↦ X) x = 0

variable {C X}

/-- The Taylor map of the unit cochain: the unit on the empty word and zero on letters. -/
def unitTaylor (e : Q.hom X X) : TensorWords R (Q.hom X X) →ₗ[R] Q.hom X X :=
  (TensorWords.counit R (Q.hom X X)).smulRight e

omit [CharP R 2] in
theorem unitTaylor_apply (e : Q.hom X X) (w : TensorWords R (Q.hom X X)) :
    unitTaylor e w = TensorWords.counit R _ w • e := by
  rfl

omit [CharP R 2] in
private theorem unitTaylor_mem {e : Q.hom X X} (he : e ∈ (Q.grading X X).piece 0) {n : ℕ}
    (z : Fin n → Q.hom X X) (d : Fin n → ZMod 2) :
    unitTaylor e (TensorWords.of R _ n (PiTensorProduct.tprod R z)) ∈
      (Q.grading X X).piece (suspDeg d) := by
  rw [unitTaylor_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : suspDeg d = 0 := by simp [suspDeg]
    rw [hs]
    exact Submodule.smul_mem _ _ he
  · rw [TensorWords.counit_of_of_ne_zero R _ (by omega), zero_smul]
    exact Submodule.zero_mem _

/-- The unit Hochschild cochain of degree zero: the coderivation inserting the unit at every
position of a word. -/
def unitCochain (U : StrictUnit C X) :
    ParityHochschild.cochains (TensorWords.deconcatenation R (Q.hom X X))
      (wordGrading (Q.grading X X)) 0 :=
  ⟨coderiv (unitTaylor U.unit), (show (2 : ZMod 2) = 0 by decide) ▸
    coderiv_mem_cochains _ fun _ z d _ ↦ unitTaylor_mem U.even z d⟩

/-- The length-zero coefficient of the unit cochain is the unit. -/
theorem nullaryComponent_unitCochain (U : StrictUnit C X) :
    ParityHochschild.nullaryComponent (unitCochain U) = U.unit := by
  rw [nullaryComponent_eq]
  change wordLetter (coderiv (unitTaylor U.unit) 1) = U.unit
  rw [wordLetter_coderiv, unitTaylor_apply, TensorWords.counit_one, one_smul]

omit [CharP R 2] in
private theorem coderiv_unitTaylor_subword (e : Q.hom X X) {n : ℕ} (x : Fin n → Q.hom X X) :
    coderiv (unitTaylor e) (TensorWords.subword R x 0 n) =
      ∑ c ∈ Finset.range (n + 1),
        wordConcat ((TensorWords.subword R x 0 c ⊗ₜ e) ⊗ₜ TensorWords.subword R x c (n - c)) := by
  rw [coderiv_subword]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  simp only [Finset.mem_range] at hc
  simp only [Nat.zero_add]
  rw [Finset.sum_eq_single c]
  · rw [Nat.sub_self, unitTaylor_apply, counit_subword x (by omega), ite_eq_left rfl, one_smul]
  · intro e' he' hne
    simp only [Finset.mem_range] at he'
    rw [unitTaylor_apply, counit_subword x (by omega), ite_eq_right (by omega), zero_smul,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

omit [AddCommGroup A] [Module K A] [CharP R 2] in
private theorem append3_apply {M : Type*} {l k : ℕ} (u : Fin l → M) (f : M) (v : Fin k → M)
    (i : ℕ) (hi : i < l + 1 + k) :
    Fin.append (Fin.append u fun _ : Fin 1 ↦ f) v ⟨i, hi⟩ =
      if h : i < l then u ⟨i, h⟩ else if h' : i = l then f else v ⟨i - (l + 1), by omega⟩ := by
  rcases lt_trichotomy i l with h | rfl | h
  · rw [dite_eq_left h, show (⟨i, hi⟩ : Fin (l + 1 + k)) = Fin.castAdd k (Fin.castAdd 1 ⟨i, h⟩)
      from rfl, Fin.append_left, Fin.append_left]
  · rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl,
      show (⟨i, hi⟩ : Fin (i + 1 + k)) = Fin.castAdd k (Fin.natAdd i (0 : Fin 1)) from rfl,
      Fin.append_left, Fin.append_right]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega),
      show (⟨i, hi⟩ : Fin (l + 1 + k)) = Fin.natAdd (l + 1) ⟨i - (l + 1), by omega⟩ from
        Fin.ext (by simp; omega), Fin.append_right]

private theorem double_eq_zero' {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    x + x = 0 := by
  rw [← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]

/-- The bar differential vanishes after insertion of a strict unit, in characteristic two. -/
private theorem taylorMap_comp_unitCochain (U : StrictUnit C X) :
    taylorMap (endOperations C.m X) ∘ₗ coderiv (unitTaylor U.unit) = 0 := by
  refine TensorWords.linearMap_ext R _ fun n x ↦ ?_
  rw [LinearMap.comp_apply, TensorWords.of_tprod_eq_subword, coderiv_unitTaylor_subword,
    map_sum, LinearMap.zero_apply]
  have hterm : ∀ (c : ℕ) (hc : c < n + 1),
      taylorMap (endOperations C.m X) (wordConcat ((TensorWords.subword R x 0 c ⊗ₜ U.unit) ⊗ₜ
        TensorWords.subword R x c (n - c))) =
      endOperations C.m X (c + 1 + (n - c)) (Fin.append (Fin.append
        (fun j : Fin c ↦ x ⟨0 + j.1, by have := j.isLt; omega⟩)
        fun _ : Fin 1 ↦ U.unit) fun j : Fin (n - c) ↦ x ⟨c + j.1, by omega⟩) := by
    intro c hc
    rw [TensorWords.subword_eq_of_tprod R x (show 0 + c ≤ n by omega),
      TensorWords.subword_eq_of_tprod R x (show c + (n - c) ≤ n by omega), wordConcat_of_tprod,
      taylorMap_of_tprod]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · -- The unit is closed.
      rw [Finset.sum_range_one, hterm 0 (by omega)]
      change endOperations C.m X 1 _ = 0
      rw [show (Fin.append (Fin.append (fun j : Fin 0 ↦ x ⟨0 + j.1, by omega⟩)
          fun _ : Fin 1 ↦ U.unit) fun j : Fin (0 - 0) ↦ x ⟨0 + j.1, by omega⟩ :
            Fin 1 → Q.hom X X) = fun _ ↦ U.unit from funext fun i ↦ by
          fin_cases i
          exact append3_apply _ _ _ 0 (by omega),
        endOperations_one, U.closed]
    · -- The two unit laws cancel in characteristic two.
      rw [Finset.sum_range_succ, Finset.sum_range_one, hterm 0 (by omega), hterm 1 (by omega)]
      change endOperations C.m X 2 _ + endOperations C.m X 2 _ = 0
      rw [endOperations_two, endOperations_two]
      simp only [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
        show (1 : Fin 2) = ⟨1, by omega⟩ from rfl, append3_apply]
      simp only [Nat.lt_irrefl, Nat.not_lt_zero, ↓reduceDIte, Nat.zero_lt_one, Nat.sub_self,
        zero_add]
      rw [U.left, U.right]
      convert double_eq_zero' (R := R) (x 0) using 2
      · rw [dite_eq_right (by omega)]
        rfl
      · rfl
  · refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [hterm c (Finset.mem_range.mp hc), endOperations_apply]
    simp only [Finset.mem_range] at hc
    exact U.higher _ (by omega) _ ⟨c, by omega⟩ (by rw [append3_apply, dite_eq_right
      (lt_irrefl _), dite_eq_left rfl])

private theorem differential_val {p : ZMod 2}
    (b : ParityHochschild.cochains (TensorWords.deconcatenation R (Q.hom X X))
      (wordGrading (Q.grading X X)) (2 : ZMod 2))
    (f : ParityHochschild.cochains (TensorWords.deconcatenation R (Q.hom X X))
      (wordGrading (Q.grading X X)) p) :
    (ParityHochschild.differential b p f).val = b.val ∘ₗ f.val + f.val ∘ₗ b.val := by
  rfl

/-- **The unit cocycle.** In characteristic two the unit cochain of a strict unit is a
Hochschild cocycle. -/
theorem differential_unitCochain (U : StrictUnit C X) :
    ParityHochschild.differential (barCochain C.toCurvedAInfinityCategory X) 0
      (unitCochain U) = 0 := by
  apply Subtype.ext
  rw [differential_val, barCochain_val, ZeroMemClass.coe_zero]
  have hb := isCoderivation_barDifferential (endOperations C.m X)
  have hu := isCoderivation_coderiv (unitTaylor U.unit)
  have hc := JainFirst.ParityHochschild.bracket_coderivation hb hu
  refine eq_zero_of_wordLetter_comp_eq_zero hc ?_
  change wordLetter ∘ₗ (barDifferential (endOperations C.m X) ∘ₗ coderiv (unitTaylor U.unit) +
    coderiv (unitTaylor U.unit) ∘ₗ barDifferential (endOperations C.m X)) = 0
  rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, barDifferential_eq,
    wordLetter_comp_coderiv, wordLetter_comp_coderiv, taylorMap_comp_unitCochain U, zero_add]
  apply LinearMap.ext
  intro w
  rw [LinearMap.comp_apply, unitTaylor_apply, LinearMap.zero_apply,
    ← LinearMap.comp_apply (TensorWords.counit R _), counit_comp_eq_zero (isCoderivation_coderiv _),
    LinearMap.zero_apply, zero_smul]

/-- The Hochschild unit class of a strict unit, in degree zero. -/
def hochschildUnitClass (U : StrictUnit C X) :
    hochschildCohomology C.toCurvedAInfinityCategory X 0 :=
  cocycleClass (hochschildComplex C.toCurvedAInfinityCategory X) 0 (unitCochain U) (by
    simp only [hochschildComplex, ParityHochschild.complex, CochainComplex.of_d]
    exact differential_unitCochain U)

/-- The cohomology class of a strict unit in `(Hom(X, X), m₁)`. -/
def endUnitClass (U : StrictUnit C X) : (endComplex C X).homology 0 :=
  cocycleClass (endComplex C X) 0 ⟨U.unit, U.even⟩ (by
    simp only [endComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact Subtype.ext U.closed)

/-- **Unit compatibility of the length-zero projection.** The length-zero projection sends the
Hochschild unit class to the class of the unit. -/
theorem nullaryCohomologyMap_hochschildUnitClass (U : StrictUnit C X) :
    (nullaryCohomologyMap C X 0).hom (hochschildUnitClass U) = endUnitClass U := by
  have hval : ((nullaryChainMap C X).f 0).hom
      (show (hochschildComplex C.toCurvedAInfinityCategory X).X 0 from unitCochain U) =
      (⟨U.unit, U.even⟩ : (Q.grading X X).piece 0) :=
    Subtype.ext (nullaryComponent_unitCochain U)
  have hy : ((endComplex C X).d 0 (0 + 1)).hom
      (((nullaryChainMap C X).f 0).hom
        (show (hochschildComplex C.toCurvedAInfinityCategory X).X 0 from unitCochain U)) = 0 := by
    rw [hval]
    simp only [endComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact Subtype.ext U.closed
  unfold nullaryCohomologyMap hochschildUnitClass endUnitClass
  exact (homologyMap_cocycleClass _ _ _ _ hy).trans (cocycleClass_congr _ _ hval _ _)

end Category

/-! ### The unit hypothesis of the Cardy deduction -/

section ClosedOpen

open CategoryTheory.Limits

universe u v w₁ v₁

variable {K : Type v} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, v} K O} (𝒜 : AInfinityCategory Q)
  {𝒞 : Type w₁} [Category.{v₁} 𝒞] [HasZeroObject 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] [IsTriangulated 𝒞]
  [HasBinaryBiproducts 𝒞] [Linear K 𝒞]

/-- **Cardy deduction with an algebraic unit.** At each object of the ambient category the
length-zero closed–open map is taken to be the composite of a closed–open map into the Hochschild
cohomology of an endomorphism algebra, the length-zero projection, and a comparison of
endomorphism cohomology with morphisms. The unit hypothesis of
`JainFirst.splitGenerator_of_cardy` is replaced by two statements. The closed–open map sends the
quantum unit to the Hochschild unit class of a strict unit, and the comparison sends the class of
the unit to the identity. The length-zero projection of the Hochschild unit class is computed by
`nullaryCohomologyMap_hochschildUnitClass`. -/
theorem splitGenerator_of_cardy_of_strictUnit
    (A : 𝒞) (P : ObjectProperty 𝒞) (hP : P.IsClassicalTriangulatedGenerator)
    {QH H T : Type*} [AddCommGroup QH] [Module K QH] [AddCommGroup H] [Module K H]
    [AddCommGroup T] [Module K T]
    (unit : QH) (CO : QH →ₗ[K] T) (OC : H →ₗ[K] QH)
    (quantumPairing : QH ≃ₗ[K] Module.Dual K QH) (hochPairing : T →ₗ[K] Module.Dual K H)
    (hCO : Function.Injective CO) (hPair : Set.InjOn hochPairing (Set.range CO))
    (hAdj : ∀ q z, quantumPairing q (OC z) = hochPairing (CO q) z)
    (obj : 𝒞 → O) (U : ∀ X, StrictUnit 𝒜 (obj X))
    (COX : ∀ X : 𝒞, QH →ₗ[K] hochschildCohomology 𝒜.toCurvedAInfinityCategory (obj X) 0)
    (comparison : ∀ X : 𝒞, (endComplex 𝒜 (obj X)).homology 0 →ₗ[K] (X ⟶ X))
    (Bar : 𝒞 → Type*) [∀ X, AddCommGroup (Bar X)] [∀ X, Module K (Bar X)]
    (annulus : ∀ X, H →ₗ[K] Bar X) (eval : ∀ X : 𝒞, Bar X →ₗ[K] (X ⟶ X))
    (hCOUnit : ∀ X, P X → COX X unit = hochschildUnitClass (U X))
    (hComparisonUnit : ∀ X, P X → comparison X (endUnitClass (U X)) = 𝟙 X)
    (hCardy : ∀ X, P X → ∀ z, eval X (annulus X z) =
      comparison X ((nullaryCohomologyMap 𝒜 (obj X) 0).hom (COX X (OC z))))
    (hFactors : ∀ X, P X → ∀ b : Bar X, eval X b ∈
      (ObjectProperty.singleton A).triangEnvelope.factorIdeal.hom X X) :
    (ObjectProperty.singleton A).IsClassicalTriangulatedGenerator :=
  splitGenerator_of_cardy A P hP unit CO OC quantumPairing hochPairing hCO hPair hAdj Bar
    (fun X ↦ comparison X ∘ₗ (nullaryCohomologyMap 𝒜 (obj X) 0).hom ∘ₗ COX X) annulus eval
    (fun X hX ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hCOUnit X hX,
        nullaryCohomologyMap_hochschildUnitClass, hComparisonUnit X hX])
    hCardy hFactors

end ClosedOpen

end JainFirst.HochschildBar
