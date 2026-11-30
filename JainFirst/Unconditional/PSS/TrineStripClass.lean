module

public import JainFirst.Unconditional.PSS.SelfSurvivingClass
public import JainFirst.FourChordDeformation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! # Strips entering and leaving the index-two trine chord (§§4–5)

Double-cover labels record the lift of the upper boundary path. The upstairs
height comparison determines the class-zero blocks. Squaring and forgetting
the label detects the even class on the weighted split product.
-/

public noncomputable section

open scoped BigOperators
namespace JainFirst.Unconditional.PSS

local notation "R₀" => DualNumber (ZMod 2)
open scoped DualNumber

/-- The rigid index equation permits three adjacent classical arrows, three
reverse adjacent arrows of intersection sum one, and the arrow 3 → 0 of sum two. -/
theorem fourChordIndex (j i : Fin 4) (d : ℕ) (h : i.val + 2 * d = j.val + 1) :
    (d = 0 ∧ i.val = j.val + 1) ∨ (d = 1 ∧ j.val = i.val + 1) ∨
    (d = 2 ∧ j = 3 ∧ i = 0) := by
  have := j.isLt
  have := i.isLt
  omega

open scoped Manifold in
/-- The upstairs height Hamiltonian uses the two poles of S³ with indices 0 and 3. -/
theorem coverHeight_poles (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TauCeti.criticalPoints (𝓡 3) (TauCeti.sphereHeight v) = {v, -v} ∧
    TauCeti.manifoldMorseIndex (𝓡 3) (TauCeti.sphereHeight v) (-v) = 0 ∧
    TauCeti.manifoldMorseIndex (𝓡 3) (TauCeti.sphereHeight v) v = 3 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact ⟨TauCeti.criticalPoints_sphereHeight v, TauCeti.manifoldMorseIndex_sphereHeight_neg v,
    TauCeti.manifoldMorseIndex_sphereHeight_self v⟩

/-- A class-zero adjacent block acts on the two lifts by multiplication by its
deck-labelled count. -/
abbrev deckBlock (a : R₀) : R₀ →ₗ[ZMod 2] R₀ := Algebra.lmul (ZMod 2) R₀ a

private theorem deck_dim : Module.finrank (ZMod 2) R₀ = 2 := by
  change Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2
  simp [Module.finrank_prod]

local instance : Module.Finite (ZMod 2) R₀ := inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2 × ZMod 2))

/-- Among the four binary deck coefficients, only ε has a rank-one block. -/
theorem deckBlock_eq_eps_of_rank_one (a : R₀)
    (hr : Module.finrank (ZMod 2) (LinearMap.range (deckBlock a)) = 1) : a = ε := by
  have ha : ¬ IsUnit a := by
    rintro ⟨u, rfl⟩
    have hs : Function.Surjective (deckBlock (u : R₀)) := fun y ↦ ⟨(↑(u⁻¹) : R₀) * y, by
      change (u : R₀) * (_ * y) = y
      rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, deck_dim] at hr
    omega
  have hfst : a.fst = 0 := by
    by_contra hf
    exact ha (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hf))
  have hn : a ≠ 0 := by
    rintro rfl
    have hz : deckBlock (0 : R₀) = 0 := map_zero _
    rw [hz, LinearMap.range_zero, finrank_bot] at hr
    contradiction
  have hbinary : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hbinary a.snd with hs | hs
  · exact False.elim (hn (TrivSqZeroExt.ext hfst hs))
  · exact TrivSqZeroExt.ext hfst hs

/-- The height comparison gives one-dimensional H⁰ and H³ and exactness at
degree one in the four-term upstairs complex. -/
@[expose] def UpstairsHeightComparison (a : Fin 3 → R₀) : Prop :=
  Module.finrank (ZMod 2) (LinearMap.ker (deckBlock (a 0))) = 1 ∧
  LinearMap.range (deckBlock (a 0)) = LinearMap.ker (deckBlock (a 1)) ∧
  Module.finrank (ZMod 2) (R₀ ⧸ LinearMap.range (deckBlock (a 2))) = 1

/-- The cohomology of the two height chords forces the three adjacent counts.
This calculation is performed before extending the binary coefficients. -/
theorem UpstairsHeightComparison.blocks {a : Fin 3 → R₀} (h : UpstairsHeightComparison a)
    (i : Fin 3) : a i = ε := by
  obtain ⟨h0, h1, h3⟩ := h
  have r0 := (deckBlock (a 0)).finrank_range_add_finrank_ker
  have r1 := (deckBlock (a 1)).finrank_range_add_finrank_ker
  have r2 := (LinearMap.range (deckBlock (a 2))).finrank_quotient_add_finrank
  rw [deck_dim, h0] at r0
  rw [deck_dim, ← h1] at r1
  rw [deck_dim, h3] at r2
  have atBlock (j : Fin 3) := deckBlock_eq_eps_of_rank_one (a j)
  fin_cases i
  · exact atBlock 0 (by omega)
  · exact atBlock 1 (by omega)
  · exact atBlock 2 (by omega)

variable {k : Type} [Field k] [CharP k 2]

/-- Extend the two deck coefficients from F₂ to the chosen field. -/
@[expose] def extendDeck (a : R₀) : DualNumber k :=
  (ZMod.castHom (dvd_refl 2) k a.fst, ZMod.castHom (dvd_refl 2) k a.snd)

@[simp] theorem extendDeck_eps : extendDeck (k := k) ε = ε := by
  apply TrivSqZeroExt.ext <;> simp [extendDeck]

/-- The four positive-area entries are the original weighted counts with the
extra deck label. Columns index inputs and rows index outputs. -/
@[expose] def liftedTrineDifferential (a : Fin 3 → R₀) (A B C E : DualNumber k) :
    Matrix (Fin 4) (Fin 4) (DualNumber k) :=
  !![0, A, 0, E; extendDeck (a 0), 0, B, 0;
     0, extendDeck (a 1), 0, C; 0, 0, extendDeck (a 2), 0]

/-- The labelled boundary and augmentation identities at the original
curvature w. The bubble on the labelled side contributes the deck element
1 + ε. Forgetting the label recovers the ordinary coefficients through x₂. -/
@[expose] def TrineCoverStrips (w : k) (outgoing incoming : Fin 4 → k) : Prop :=
  ∃ (a : Fin 3 → R₀) (A B C E : DualNumber k),
    let L := liftedTrineDifferential a A B C E
    UpstairsHeightComparison a ∧
    L * L = Matrix.diagonal (fun _ => TrivSqZeroExt.inl w +
      (1 + (ε : DualNumber k)) * TrivSqZeroExt.inl w) ∧
    (∀ j, outgoing j = (L j 2).fst) ∧ (∀ j, incoming j = (L 2 j).fst)

/-- At zero curvature the augmented four-chord matrix vanishes. Its column
and row at x₂ give the two coefficients required for the vertex product. -/
theorem TrineCoverStrips.vanish {w : k} {outgoing incoming : Fin 4 → k}
    (h : TrineCoverStrips w outgoing incoming) (hw : w = 0) :
    (∀ j, outgoing j = 0) ∧ (∀ j, incoming j = 0) := by
  obtain ⟨a, A, B, C, E, height, hsq, hout, hin⟩ := h
  have hmatrix : liftedTrineDifferential a A B C E = FourChordDeformation.differential A B C E := by
    simp [liftedTrineDifferential, FourChordDeformation.differential, height.blocks]
  rw [hmatrix, hw] at hsq
  simp only [TrivSqZeroExt.inl_zero, mul_zero, add_zero, Matrix.diagonal_zero] at hsq
  have hz := FourChordDeformation.specialized_differential_eq_zero A B C E hsq
  constructor <;> intro j
  · rw [hout, hmatrix]
    exact congrFun (congrFun hz j) 2
  · rw [hin, hmatrix]
    exact congrFun (congrFun hz 2) j

/-- One moving factor, with every other coordinate stationary at chord 2.
The variable tuple is the target for an outgoing count and the source for an
incoming count. -/
@[expose] def selectedProductCoeff {ι : Type} [Fintype ι] (entry : ι → Fin 4 → k) (z : ι → Fin 4) : k := by
  classical
  exact ∑ v, if ∀ w, w ≠ v → z w = 2 then entry v (z v) else 0

variable {O : Type} {G : O → O → Type} [∀ X Y, Fintype (G X Y)]
  (deg : ∀ X Y, G X Y → ZMod 2)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) deg)) (a : O)

/-- A zero input row and a zero output column give the cycle and its coefficient
functional on the literal self complex. -/
theorem survivingClass_of_generator (g : G a a) (heven : deg a a g = 0)
    (hcycle : ∀ y, selfDifferential deg C a (Finsupp.single g 1) y = 0)
    (hrow : ∀ x, selfDifferential deg C a (Finsupp.single x 1) g = 0) :
    SelfSurvivingClass deg C a := by
  classical
  refine ⟨Finsupp.single g 1, fun y => if y = g then 1 else 0,
    Finsupp.ext hcycle, ?_, ?_, ?_⟩
  · intro b
    simp [selfDifferential_apply deg C a b g, hrow]
  · simp
  · intro x hx
    by_cases h : g = x
    · exact h ▸ heven
    · exact False.elim (hx (Finsupp.single_eq_of_ne (Ne.symm h)))

/-- The two strip counts on the product through the all-index-two tuple,
up to multiplication by the unit from the chosen caps at those endpoints. -/
@[expose] def SelectedProductStrips {ι : Type} [Fintype ι] (e : G a a ≃ (ι → Fin 4))
    (outgoing incoming : ι → Fin 4 → k) : Prop :=
  let c := e.symm (fun _ => 2)
  (∀ y, Associated (selfDifferential deg C a (Finsupp.single c 1) y)
    (selectedProductCoeff outgoing (e y))) ∧
  (∀ x, Associated (selfDifferential deg C a (Finsupp.single x 1) c)
    (selectedProductCoeff incoming (e x)))

/-- Inserting stationary factors in the two families of strips detects the
even product class by its own coefficient functional. -/
theorem survivingClass_of_selectedTrineStrips {ι : Type} [Fintype ι]
    (e : G a a ≃ (ι → Fin 4)) (outgoing incoming : ι → Fin 4 → k)
    (hsplit : SelectedProductStrips deg C a e outgoing incoming)
    (hlocal : ∀ v, (∀ j, outgoing v j = 0) ∧ (∀ j, incoming v j = 0))
    (heven : deg a a (e.symm (fun _ => 2)) = 0) : SelfSurvivingClass deg C a := by
  apply survivingClass_of_generator deg C a _ heven
  · intro y
    apply (hsplit.1 y).eq_zero_iff.mpr
    simp [selectedProductCoeff, fun v => (hlocal v).1]
  · intro x
    apply (hsplit.2 x).eq_zero_iff.mpr
    simp [selectedProductCoeff, fun v => (hlocal v).2]

end JainFirst.Unconditional.PSS
