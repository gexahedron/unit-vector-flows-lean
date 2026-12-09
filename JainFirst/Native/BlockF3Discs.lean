module

public import JainFirst.Native.BlockF3Data
public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.Floer.V4.Cards.PotentialCounts
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.SliceTriangleCounts
import all JainFirst.Floer.DiscPotential

/-!
# The fixed-disc fibres and potentials for relative strip data

The lower and upper disc structures are the prescribed product structure on
the entire target. Their actual evaluation fibres have six and three elements,
respectively, for every chord of any zero-Hamiltonian strip datum. The explicit
class-preserving correspondences also give endpoint-independent potentials
for every actual brane lift, without changing or specializing its weights.

These results discharge the finiteness and scalar-potential clauses. They do
not identify the weak disc completion with V2's raw jet completion or construct
the automorphism slices required by `DiscEndpointAcceptance`.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev J₀ := potentialProductStructure (Fin 3)

private def supportFiberEquiv {L L' : Set (Fin 3 → UnitSphere)} (h : L = L')
    (μ : DiscClass L → ℤ) (p : L) (q : L') (hq : q.val = p.val) :
    MaslovTwoEvaluationFiber J₀ μ p ≃ MaslovTwoEvaluationFiber J₀ (h ▸ μ) q := by
  subst L'
  have heq : q = p := Subtype.ext hq
  subst q
  exact Equiv.refl _

private theorem supportFiberEquiv_class {L L' : Set (Fin 3 → UnitSphere)} (h : L = L')
    (μ : DiscClass L → ℤ) (p : L) (q : L') (hq : q.val = p.val)
    (u : MaslovTwoEvaluationFiber J₀ μ p) :
    (supportFiberEquiv h μ p q hq u).1.val = h ▸ u.1.val := by
  subst L'
  have heq : q = p := Subtype.ext hq
  subst q
  rfl

/-- The six actual lower relative classes, in the literal tilted block support. -/
def lowerDiscClass (t : ℝ) (v : Fin 3 × Bool) : DiscClass (vertexTorus t) :=
  (Torus.movedSupport_vertexRotations t) ▸
    Floer.TiltedTorus.classMap (productRotation (Torus.vertexRotations t))
      (mapsTo_rotation (Torus.vertexRotations t) (cliffordTorus (Fin 3))) (Torus.hemisphere v)

/-- The lower correspondence retains every relative class after rotation and support transport. -/
def lowerEvaluationEquiv {t : ℝ} (c : Corner t) :
    (Fin 3 × Bool) ≃ MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      (Native.BlockG.lowerMaslov t) ⟨c.val, c.property.1⟩ :=
  (Torus.rotatedEvaluationEquiv (Torus.vertexRotations t) (cornerTorusBasePoint c)).trans
    (supportFiberEquiv (Torus.movedSupport_vertexRotations t) _ _
      ⟨c.val, c.property.1⟩ (moved_cornerTorusBasePoint c).symm)

/-- The lower parametrization computes the literal integral class of its native fibre point. -/
theorem lowerEvaluationEquiv_class {t : ℝ} (c : Corner t) (v : Fin 3 × Bool) :
    (lowerEvaluationEquiv c v).1.val = lowerDiscClass t v := by
  change (supportFiberEquiv (Torus.movedSupport_vertexRotations t) _ _
    ⟨c.val, c.property.1⟩ (moved_cornerTorusBasePoint c).symm
      (Torus.rotatedEvaluationEquiv (Torus.vertexRotations t) (cornerTorusBasePoint c) v)).1.val = _
  rw [supportFiberEquiv_class, Torus.rotatedEvaluationEquiv_class]
  rfl

private def triangleEvaluationEquiv (p : triangle) :
    Fin 3 ≃ MaslovTwoEvaluationFiber triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) p := by
  let (i : Fin 3) := subsingleton_triangleClassFiber i p
  let pick (i : Fin 3) := (nonempty_triangleClassFiber i p).some
  let first : Fin 3 ≃ Σ i, DiscEvaluationFiber triangleProductStructure
      (trineDiagonalBasis i) p :=
    Equiv.ofBijective (fun i ↦ ⟨i, pick i⟩) ⟨fun _ _ h ↦ congrArg Sigma.fst h, by
      rintro ⟨i, u⟩
      exact ⟨i, congrArg (Sigma.mk i) (Subsingleton.elim _ _)⟩⟩
  exact first.trans (classEvaluationPartition triangleProductStructure
    (fun B ↦ trineRelativeMaslov B) p trineDiagonalBasis trineDiagonalBasis.injective
      trineRelativeMaslov_diagonalBasis triangle_product_maslovTwo_support)

private theorem triangleEvaluationEquiv_class (p : triangle) (i : Fin 3) :
    (triangleEvaluationEquiv p i).1.val = trineDiagonalBasis i := by
  unfold triangleEvaluationEquiv
  rfl

/-- The three actual upper relative classes in the indexed sphere-product target. -/
def upperDiscClass (i : Fin 3) : DiscClass (M := Fin 3 → UnitSphere) trine :=
  Native.BlockG.triangleClassEquiv.symm (trineDiagonalBasis i)

/-- The upper classwise correspondence uses the actual regrouping of sphere coordinates. -/
def upperEvaluationEquiv {t : ℝ} (c : Corner t) :
    Fin 3 ≃ MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      Native.BlockG.upperMaslov ⟨c.val, c.property.2⟩ :=
  (triangleEvaluationEquiv (cornerTriangle c)).trans (Native.BlockG.upperFiberEquiv c).symm

private theorem upperFiberEquiv_class {t : ℝ} (c : Corner t)
    (u : MaslovTwoEvaluationFiber J₀ Native.BlockG.upperMaslov ⟨c.val, c.property.2⟩) :
    (Native.BlockG.upperFiberEquiv c u).1.val = Native.BlockG.triangleClassEquiv u.1.val := rfl

/-- The upper parametrization retains the actual integral disc class. -/
theorem upperEvaluationEquiv_class {t : ℝ} (c : Corner t) (i : Fin 3) :
    (upperEvaluationEquiv c i).1.val = upperDiscClass i := by
  apply Native.BlockG.triangleClassEquiv.injective
  rw [upperDiscClass, LinearEquiv.apply_symm_apply]
  have h := upperFiberEquiv_class c (upperEvaluationEquiv c i)
  change (Native.BlockG.upperFiberEquiv c
    ((Native.BlockG.upperFiberEquiv c).symm (triangleEvaluationEquiv (cornerTriangle c) i))).1.val =
      Native.BlockG.triangleClassEquiv (upperEvaluationEquiv c i).1.val at h
  rw [Equiv.apply_symm_apply, triangleEvaluationEquiv_class] at h
  exact h.symm

/-- The actual lower fibre is finite at every corner, without an analytic premise. -/
instance finite_lowerFiber {t : ℝ} (c : Corner t) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      (Native.BlockG.lowerMaslov t) ⟨c.val, c.property.1⟩) :=
  Finite.of_equiv _ (lowerEvaluationEquiv c)

/-- The actual upper fibre is finite at every corner, without an analytic premise. -/
instance finite_upperFiber {t : ℝ} (c : Corner t) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      Native.BlockG.upperMaslov ⟨c.val, c.property.2⟩) :=
  Finite.of_equiv _ (upperEvaluationEquiv c)

variable {k : Type} [Field k]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of (Fin 3 → UnitSphere))}

/-- The common lower scalar is the sum of the weights of the six actual classes. -/
def lowerPotential {t : ℝ}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t))
      (ModuleCat.of ℤ (Additive kˣ)) χ) : k :=
  ∑ v : Fin 3 × Bool, (Additive.toMul (β.evaluate (lowerDiscClass t v)) : kˣ).val

/-- The common upper scalar is the sum of the weights of the three actual classes. -/
def upperPotential
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine)
      (ModuleCat.of ℤ (Additive kˣ)) χ) : k :=
  ∑ i : Fin 3, (Additive.toMul (β.evaluate (upperDiscClass i)) : kˣ).val

/-- The actual lower potential has the same value at every corner, for any fixed lift. -/
theorem lower_discPotential_eq {t : ℝ} (c : Corner t)
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t))
      (ModuleCat.of ℤ (Additive kˣ)) χ) :
    discPotential (potentialProductStructure (Fin 3)) β (Native.BlockG.lowerMaslov t)
      ⟨c.val, c.property.1⟩ = lowerPotential β :=
  discPotential_eq_sum_of_classEquiv _ _ _ (lowerEvaluationEquiv c) (lowerDiscClass t)
    (lowerEvaluationEquiv_class c) β

/-- The actual upper potential has the same value at every corner, for any fixed lift. -/
theorem upper_discPotential_eq {t : ℝ} (c : Corner t)
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine)
      (ModuleCat.of ℤ (Additive kˣ)) χ) :
    discPotential (potentialProductStructure (Fin 3)) β Native.BlockG.upperMaslov
      ⟨c.val, c.property.2⟩ = upperPotential β :=
  discPotential_eq_sum_of_classEquiv _ _ _ (upperEvaluationEquiv c) upperDiscClass
    (upperEvaluationEquiv_class c) β

/-- The lower endpoint fibre has precisely six elements, for every allowed strip datum. -/
theorem card_lowerFiber_chord (A : BlockPairData)
    (hH : ∀ r x, A.hamiltonian (r, x) = 0) {t : ℝ}
    (x : HamiltonianChord A (vertexTorus t) trine) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      (Native.BlockG.lowerMaslov t) ⟨x.val chordStart, x.property.1⟩) = 6 := by
  obtain ⟨c, rfl⟩ := (cornerChordEquiv A hH t).surjective x
  exact (Nat.card_congr (lowerEvaluationEquiv c).symm).trans (by simp)

/-- The upper endpoint fibre has precisely three elements, for every allowed strip datum. -/
theorem card_upperFiber_chord (A : BlockPairData)
    (hH : ∀ r x, A.hamiltonian (r, x) = 0) {t : ℝ}
    (x : HamiltonianChord A (vertexTorus t) trine) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      Native.BlockG.upperMaslov ⟨x.val chordFinish, x.property.2.1⟩) = 3 := by
  obtain ⟨c, rfl⟩ := (cornerChordEquiv A hH t).surjective x
  exact (Nat.card_congr (upperEvaluationEquiv c).symm).trans (by simp)

/-- The milestone's lower finiteness field is independent of the generic strip path. -/
theorem finiteLower (A : BlockPairData) (hH : ∀ r x, A.hamiltonian (r, x) = 0)
    {t : ℝ} (x : HamiltonianChord A (vertexTorus t) trine) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      (Native.BlockG.lowerMaslov t) ⟨x.val chordStart, x.property.1⟩) :=
  Nat.finite_of_card_ne_zero (by rw [card_lowerFiber_chord A hH x]; norm_num)

/-- The milestone's upper finiteness field is independent of the generic strip path. -/
theorem finiteUpper (A : BlockPairData) (hH : ∀ r x, A.hamiltonian (r, x) = 0)
    {t : ℝ} (x : HamiltonianChord A (vertexTorus t) trine) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
      Native.BlockG.upperMaslov ⟨x.val chordFinish, x.property.2.1⟩) :=
  Nat.finite_of_card_ne_zero (by rw [card_upperFiber_chord A hH x]; norm_num)

/-- The exact lower scalar-potential field for every chord of the relative datum. -/
theorem lowerPotential_chord (A : BlockPairData) (hH : ∀ r x, A.hamiltonian (r, x) = 0)
    {t : ℝ} (x : HamiltonianChord A (vertexTorus t) trine)
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t))
      (ModuleCat.of ℤ (Additive kˣ)) χ) :
    letI := finiteLower A hH x
    discPotential (potentialProductStructure (Fin 3)) β (Native.BlockG.lowerMaslov t)
      ⟨x.val chordStart, x.property.1⟩ = lowerPotential β := by
  obtain ⟨c, rfl⟩ := (cornerChordEquiv A hH t).surjective x
  exact lower_discPotential_eq c β

/-- The exact upper scalar-potential field for every chord of the relative datum. -/
theorem upperPotential_chord (A : BlockPairData) (hH : ∀ r x, A.hamiltonian (r, x) = 0)
    {t : ℝ} (x : HamiltonianChord A (vertexTorus t) trine)
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine)
      (ModuleCat.of ℤ (Additive kˣ)) χ) :
    letI := finiteUpper A hH x
    discPotential (potentialProductStructure (Fin 3)) β Native.BlockG.upperMaslov
      ⟨x.val chordFinish, x.property.2.1⟩ = upperPotential β := by
  obtain ⟨c, rfl⟩ := (cornerChordEquiv A hH t).surjective x
  exact upper_discPotential_eq c β

end JainFirst.Native.Slice.Block.F3
