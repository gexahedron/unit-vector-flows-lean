module

public import JainFirst.Floer.V2.BubblePotentials
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.V2.MonotoneCounts
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# The unary boundary identity before equal-potential cancellation

The quadratic unary coefficient is the coefficient of the square of the positive unary
operation. Its boundary contains both stationary-strip bubbles. It equals the sum of the
two actual endpoint potentials times the Kronecker delta. Equality of potentials is used
only in the subsequent uncurved specialization, never in the class-labelled boundary.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped Classical ContDiff Manifold

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V2

private theorem positiveUnary {k O : Type} [CommRing k]
    {Q : ParityLinearQuiver k O} (m : Q.Operations) (X Y : O) (a : Q.hom X Y) :
    m.positiveStasheff ![X, Y] ![Q.ι X Y a] =
      Q.ι X Y (m.differential X Y (m.differential X Y a)) := by
  rw [ParityLinearQuiver.Operations.positiveStasheff, Fin.sum_univ_one]
  change (∑ p : Fin 1, m.insertion ![X, Y] ⟨1, p⟩ ![Q.ι X Y a]) = _
  rw [Fin.sum_univ_one, ParityLinearQuiver.Operations.insertion_apply]
  let b : AInfinityBlock 1 := ⟨1, 0⟩
  have hi : b.innerPath ![X, Y] = ![X, Y] := by
    funext i
    fin_cases i <;> rfl
  have ho : b.outerPath ![X, Y] = ![X, Y] := by
    funext i
    fin_cases i <;> rfl
  have hx : b.innerInputs ![Q.ι X Y a] = ![Q.ι X Y a] := by
    funext i
    fin_cases i
    rfl
  have hr (v : Q.ambient) : b.replaceInputs ![Q.ι X Y a] v = ![v] := by
    funext i
    fin_cases i
    rfl
  change m.extend (b.outerPath ![X, Y])
    (b.replaceInputs ![Q.ι X Y a] (m.extend (b.innerPath ![X, Y])
      (b.innerInputs ![Q.ι X Y a]))) = _
  rw [hi, ho, hx, hr]
  exact (congrArg (fun v : Q.ambient ↦ m.extend ![X, Y] ![v])
    (ParityLinearQuiver.Operations.extend_one (Q := Q) m X Y a)).trans
      (ParityLinearQuiver.Operations.extend_one (Q := Q) m X Y (m.differential X Y a))

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ j, DiscClass (L j) → ℤ)
  {k : Type} [Field k] [CharP k 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
      Finite (StationaryBubbles D J μ n X x z)]
  [∀ X Y (z : D.Generators X Y), Finite (MaslovTwoEvaluationFiber (J X) (μ X)
    ⟨z.val chordStart, z.property.1⟩)]
  [∀ X Y (z : D.Generators X Y), Finite (MaslovTwoEvaluationFiber (J Y) (μ Y)
    ⟨z.val chordFinish, z.property.2.1⟩)]

/-- The bubble-corrected unary count identity. It is conditional on actual stable gluing,
and does not assume equal disc potentials or a strict unit on chord generators. -/
theorem weightedQuadratic_unary_of_gluing (hglue : BubbleInclusiveGluing D J μ)
    (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X 1)) :
    (monotoneCounts D w).quadraticCoefficient X x z =
      if x 0 = z then
        endpointPotential J μ w (X 0) ⟨z.val chordStart, z.property.1⟩ +
          endpointPotential J μ w (X 1) ⟨z.val chordFinish, z.property.2.1⟩
      else 0 := by
  have h := congrArg (FloerCountData.weightSpecialization w)
    (positiveQuadratic_add_bubbles D J μ
      (stableBoundaryParity_of_gluing D J μ hglue) (by omega : 0 < 1) X x z)
  have hmap : FloerCountData.weightSpecialization w
      ((positiveClassCounts D).quadraticCoefficient X x z) =
      (monotoneCounts D w).quadraticCoefficient X x z := by
    simp only [monotoneCounts, FloerCountData.quadraticCoefficient, FloerCountData.map,
      map_sum, map_mul]
  rw [map_add, map_zero, hmap, weightedBubbleCount_unary] at h
  have hdup (a : k) : a + a = 0 := by
    rw [← two_mul, CharTwo.two_eq_zero, zero_mul]
  exact add_right_cancel (h.trans (hdup _).symm)

/-- If both endpoint evaluations are identified with the brane potentials, the coefficient
of `d²` is `(W₀ + W₁) δ`. In characteristic two subtraction has become addition. -/
theorem weightedQuadratic_unary_eq_potential (hglue : BubbleInclusiveGluing D J μ)
    (potential : O → k)
    (hLower : ∀ X Y (z : D.Generators X Y),
      endpointPotential J μ w X ⟨z.val chordStart, z.property.1⟩ = potential X)
    (hUpper : ∀ X Y (z : D.Generators X Y),
      endpointPotential J μ w Y ⟨z.val chordFinish, z.property.2.1⟩ = potential Y)
    (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X 1)) :
    (monotoneCounts D w).quadraticCoefficient X x z =
      if x 0 = z then potential (X 0) + potential (X 1) else 0 := by
  rw [weightedQuadratic_unary_of_gluing D J μ w hglue X x z, hLower, hUpper]

/-- The actual positive unary operation squares to the sum of the brane potentials.
This is the stationary-strip bubble equation on arbitrary cochains, without any strict
unit assumption. In particular the equal-potential category has square-zero differential. -/
theorem unarySquare_of_gluing (hglue : BubbleInclusiveGluing D J μ)
    (potential : O → k)
    (hLower : ∀ X Y (z : D.Generators X Y),
      endpointPotential J μ w X ⟨z.val chordStart, z.property.1⟩ = potential X)
    (hUpper : ∀ X Y (z : D.Generators X Y),
      endpointPotential J μ w Y ⟨z.val chordFinish, z.property.2.1⟩ = potential Y)
    (X Y : O) (a : D.Generators X Y →₀ k) :
    let m := (monotoneCounts D w).operations D.degree
    m.differential X Y (m.differential X Y a) = (potential X + potential Y) • a := by
  classical
  let c := monotoneCounts D w
  let Q := FloerCountData.cochainQuiver (R := k) D.degree
  let m := c.operations D.degree
  have hcurv (Z : O) : m.curvature Z = 0 := by
    change c.operations D.degree 0 ![Z] (fun i ↦ i.elim0) = 0
    rw [FloerCountData.operations_apply]
    have hz (x : ∀ i : Fin 0, D.Generators ((![Z]) i.castSucc) ((![Z]) i.succ)) :
        c.generatorValue ![Z] x = 0 := by
      ext z
      rw [FloerCountData.generatorValue_apply]
      exact monotoneCounts_zero D w ![Z] x z
    simp only [hz, smul_zero, Finset.sum_const_zero]
  have hgen (z : D.Generators X Y) :
      m.differential X Y (m.differential X Y (Finsupp.single z 1)) =
        (potential X + potential Y) • Finsupp.single z 1 := by
    let x : ∀ i : Fin 1, D.Generators ((![X, Y]) i.castSucc) ((![X, Y]) i.succ) :=
      Fin.snoc (fun i ↦ i.elim0) z
    have h := c.stasheff_on_generators D.degree ![X, Y] x
    rw [ParityLinearQuiver.Operations.stasheff_eq_positive _ _ _ hcurv] at h
    have hx : (fun i : Fin 1 ↦ Q.ι ((![X, Y]) i.castSucc) ((![X, Y]) i.succ)
        (Finsupp.single (x i) 1)) = ![Q.ι X Y (Finsupp.single z 1)] := by
      funext i
      fin_cases i
      rfl
    rw [hx, positiveUnary] at h
    have hv := Q.inclusion_injective X Y h
    change m.differential X Y (m.differential X Y (Finsupp.single z 1)) = _ at hv
    rw [hv]
    have hc (y : D.Generators X Y) : c.quadraticCoefficient ![X, Y] x y =
        if z = y then potential X + potential Y else 0 :=
      weightedQuadratic_unary_eq_potential D J μ w hglue potential hLower hUpper
        ![X, Y] x y
    simp [hc, ite_smul, add_smul]
  have he : m.differential X Y ∘ₗ m.differential X Y =
      (potential X + potential Y) • LinearMap.id := by
    apply (Finsupp.basisSingleOne : Module.Basis (D.Generators X Y) k _).ext
    intro z
    exact hgen z
  exact LinearMap.congr_fun he a

end JainFirst.Floer.V2
