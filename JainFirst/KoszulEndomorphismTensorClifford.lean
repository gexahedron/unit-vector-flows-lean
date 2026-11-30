module

public import TauCeti.Algebra.Homology.Curved.Tensor
public import TauCeti.Algebra.Homology.Curved.Composition
import all TauCeti.Algebra.Homology.Curved.Duplex
import all TauCeti.Algebra.Homology.Curved.HomComplex
import all TauCeti.Algebra.Homology.Curved.Tensor
import all TauCeti.Algebra.Homology.Curved.Composition

/-!
# Odd endomorphisms of a tensor product of curved duplexes

For curved duplexes `X`, `Y` an odd endomorphism `h` of `X` induces the odd endomorphism
`h ⊗ 1` of `X ⊗ Y`, and an odd endomorphism `k` of `Y` induces `1 ⊗ k` with the Koszul sign
`ε ⊗ k`. At cochain level (no homotopies needed):

* `(h ⊗ 1)(h' ⊗ 1) = (h h') ⊗ 1` and `(1 ⊗ k)(1 ⊗ k') = 1 ⊗ (k k')`;
* `(h ⊗ 1)(1 ⊗ k) + (1 ⊗ k)(h ⊗ 1) = 0`;
* the differential of `X ⊗ Y` is `d_X ⊗ 1 + 1 ⊗ d_Y`, hence
  `D(h ⊗ 1) = (D h) ⊗ 1` and `D(1 ⊗ k) = 1 ⊗ (D k)`.

So cocycles go to cocycles and the Clifford relations of the factors combine into the
Clifford relations of the tensor product. Compositions are `TauCeti.CurvedDuplex.compOddOdd`,
in diagrammatic order.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti
open TauCeti.CurvedDuplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.KoszulEndomorphismTensor

universe u v w'

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w'} [CommRing R] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [HasBinaryBiproducts C]
  {v w : R} {X : CurvedDuplex C v} {Y : CurvedDuplex C w}

/-- The odd cochain given by the two differentials. -/
def dCochain (Z : CurvedDuplex C v) : OddCochain Z Z := (Z.d₀, Z.d₁)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [HasBinaryBiproducts C] in
/-- The odd differential of the Hom complex is the graded commutator with `d`. -/
theorem oddDifferential_eq_comp (Z : CurvedDuplex C v) (h : OddCochain Z Z) :
    oddDifferential Z Z h = compOddOdd (dCochain Z) h + compOddOdd h (dCochain Z) := by
  rw [oddDifferential_apply]
  ext <;> simp [dCochain]

variable (Y) in
/-- `h ⊗ 1` for an odd endomorphism `h` of `X`. -/
def oddLeft : OddCochain X X →ₗ[R] OddCochain (tensorObj X Y) (tensorObj X Y) where
  toFun h := (Biprod.ofComponents (h.1 ▷ Y.X₀) 0 0 (h.2 ▷ Y.X₁),
    Biprod.ofComponents (h.2 ▷ Y.X₀) 0 0 (h.1 ▷ Y.X₁))
  map_add' h h' := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  map_smul' r h := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

variable (X) in
/-- `1 ⊗ k` (with the Koszul sign) for an odd endomorphism `k` of `Y`. -/
def oddRight : OddCochain Y Y →ₗ[R] OddCochain (tensorObj X Y) (tensorObj X Y) where
  toFun k := (Biprod.ofComponents 0 (X.X₀ ◁ k.1) (-(X.X₁ ◁ k.2)) 0,
    Biprod.ofComponents 0 (-(X.X₁ ◁ k.1)) (X.X₀ ◁ k.2) 0)
  map_add' k k' := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp <;> abel
  map_smul' r k := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

variable (Y) in
/-- `f ⊗ 1` for an even endomorphism `f` of `X`. -/
def evenLeft : EvenCochain X X →ₗ[R] EvenCochain (tensorObj X Y) (tensorObj X Y) where
  toFun f := (biprod.map (f.1 ▷ Y.X₀) (f.2 ▷ Y.X₁), biprod.map (f.2 ▷ Y.X₀) (f.1 ▷ Y.X₁))
  map_add' f f' := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  map_smul' r f := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

variable (X) in
/-- `1 ⊗ g` for an even endomorphism `g` of `Y`. -/
def evenRight : EvenCochain Y Y →ₗ[R] EvenCochain (tensorObj X Y) (tensorObj X Y) where
  toFun g := (biprod.map (X.X₀ ◁ g.1) (X.X₁ ◁ g.2), biprod.map (X.X₁ ◁ g.1) (X.X₀ ◁ g.2))
  map_add' g g' := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  map_smul' r g := by
    ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

theorem evenLeft_id :
    evenLeft Y ((𝟙 X.X₀, 𝟙 X.X₁) : EvenCochain X X) =
      ((𝟙 (tensorObj X Y).X₀, 𝟙 (tensorObj X Y).X₁) : EvenCochain _ _) := by
  ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [evenLeft]

theorem evenRight_id :
    evenRight X ((𝟙 Y.X₀, 𝟙 Y.X₁) : EvenCochain Y Y) =
      ((𝟙 (tensorObj X Y).X₀, 𝟙 (tensorObj X Y).X₁) : EvenCochain _ _) := by
  ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [evenRight]

/-- The differential of `X ⊗ Y` is `d_X ⊗ 1 + 1 ⊗ d_Y`. -/
theorem dCochain_tensorObj :
    dCochain (tensorObj X Y) = oddLeft Y (dCochain X) + oddRight X (dCochain Y) := by
  ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [dCochain, oddLeft, oddRight, tensorD₀, tensorD₁]

/-- `(h ⊗ 1)(h' ⊗ 1) = (h h') ⊗ 1`. -/
theorem compOddOdd_oddLeft (h h' : OddCochain X X) :
    compOddOdd (oddLeft Y h) (oddLeft Y h') = evenLeft Y (compOddOdd h h') := by
  ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [oddLeft, evenLeft, ← comp_whiskerRight]

/-- `(1 ⊗ k)(1 ⊗ k') = 1 ⊗ (k k')`. -/
theorem compOddOdd_oddRight (k k' : OddCochain Y Y) :
    compOddOdd (oddRight X k) (oddRight X k') = evenRight X (compOddOdd k k') := by
  ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [oddRight, evenRight, ← whiskerLeft_comp]

/-- **Anticommutation.** `(h ⊗ 1)(1 ⊗ k) + (1 ⊗ k)(h ⊗ 1) = 0` at cochain level. -/
theorem compOddOdd_oddLeft_oddRight (h : OddCochain X X) (k : OddCochain Y Y) :
    compOddOdd (oddLeft Y h) (oddRight X k) + compOddOdd (oddRight X k) (oddLeft Y h) = 0 := by
  ext <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [oddLeft, oddRight, whisker_exchange]

/-- `D(h ⊗ 1) = (D h) ⊗ 1`. -/
theorem oddDifferential_oddLeft (h : OddCochain X X) :
    oddDifferential _ _ (oddLeft Y h) = evenLeft Y (oddDifferential X X h) := by
  rw [oddDifferential_eq_comp, oddDifferential_eq_comp, dCochain_tensorObj]
  simp only [map_add, LinearMap.add_apply, compOddOdd_oddLeft]
  have := compOddOdd_oddLeft_oddRight (Y := Y) h (dCochain Y)
  rw [add_add_add_comm, add_comm (compOddOdd (oddRight X (dCochain Y)) _), this, add_zero]

/-- `D(1 ⊗ k) = 1 ⊗ (D k)`. -/
theorem oddDifferential_oddRight (k : OddCochain Y Y) :
    oddDifferential _ _ (oddRight X k) = evenRight X (oddDifferential Y Y k) := by
  rw [oddDifferential_eq_comp, oddDifferential_eq_comp, dCochain_tensorObj]
  simp only [map_add, LinearMap.add_apply, compOddOdd_oddRight]
  have := compOddOdd_oddLeft_oddRight (X := X) (dCochain X) k
  rw [add_add_add_comm, this, zero_add]

end JainFirst.KoszulEndomorphismTensor
