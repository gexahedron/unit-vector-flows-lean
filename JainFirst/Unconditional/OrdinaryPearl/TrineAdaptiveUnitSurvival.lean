module

public import JainFirst.Unconditional.OrdinaryPearl.TrineUnitSurvival
public import JainFirst.Unconditional.OrdinaryPearl.LocalComplexCanonical
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryWeights

/-!
# The unit of the explicit adapted trine pearl count survives, unconditionally

The ordinary frame models `OrdinaryMorse.frameModels t h a` use the pulled-back field
`Cup.inputField`, whose flow is chosen non-explicitly (`rp3SymmetricField` is a
`Classical.choose`). Their Maslov-four top-to-minimum strings contain two-bead
configurations whose matching is a finite-time flow problem for that unknown flow, so
neither their finiteness nor their parity can be read off by an explicit computation (see
the Gate 5 state file, section "gate5b").

This module uses instead one actual trine Morse datum whose unary table is already fully
counted in the project: the sheared trine Morse function `trineShearMorseFunction` with the
explicit adapted pseudo-gradient `DiagonalMorse.trineAdaptiveField` (the negative gradient of
a smooth metric, `AdaptiveUnary.trineAdaptiveField_exists_metric`) and the product structure
`J₀ = triangleProductStructure`. Its unary pearl family `adaptiveUnaryFamily` consists of the
complete-trajectory translation quotients and all expected-dimension-zero actual pearl strings
(ordered two-marked `J₀`-disc orbits in nonzero classes, positive flow times of the actual
field, both outer half-trajectories).

Proved here, with no hypotheses:
* every fibre is finite (`adaptiveUnaryFamily_finiteFibres`), with the exact class table
  (`adaptiveUnaryFamily_class_card`); positive controls: the `(1,0)` and `(3,0)` fibres have
  three actual configurations each;
* realization: the family is the expected-dimension-zero locus of the whole actual unbroken
  configuration space, class-preservingly (`adaptiveUnaryRealization`);
* for every admissible weight triple every weighted entry vanishes
  (`adaptiveUnary_weightedCount_eq_zero`); in particular the Maslov-four entry `(3,0)`
  vanishes because its three configurations have classes `b₁ + b₀`, `b₁ + b₁`, `b₂ + b₁`;
* the unit `e₀` is a cycle and `λ = (· 0)` kills the image with `λ e₀ = 1`
  (`adaptiveTrine_unitClass`), and the count complex is the canonical one.

Regularity of the counted configurations (transverse cut-out) is not asserted here.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful JainFirst.PaperFaithful.Pearl JainFirst.PaperFaithful.Pearl2
open JainFirst.PaperFaithful.Pearl2.DiagonalMorse JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => IntegralTrineRelativeSecondHomology

/-- The empty operation family. Only its unary arity is replaced by the actual adapted
unary branches; no other arity is used here. -/
@[expose] def adaptiveBaseFamily : FirstUnaryOperationSelection.Family where
  moduli _ _ _ := PEmpty
  relClass _ _ _ a := a.elim

/-- The actual unary pearl family of the explicit adapted trine datum at `J₀`: input `i`,
output `z`, pure part the complete-trajectory translation quotient (only for `i + 1 = z`),
positive part all expected-dimension-zero actual pearl strings. -/
@[expose] def adaptiveUnaryFamily : MapFamily (Fin 4) (Fin 4) Λ where
  moduli i z := (AdaptiveUnary.withAdaptivePureUnary adaptiveBaseFamily).moduli 1 ![i] z
  relClass i z := (AdaptiveUnary.withAdaptivePureUnary adaptiveBaseFamily).relClass 1 ![i] z

/-- **Finiteness (proved, not read off `Nat.card`).** Every fibre is finite. -/
theorem adaptiveUnaryFamily_finiteFibres : adaptiveUnaryFamily.FiniteFibres :=
  fun i z ↦ AdaptiveUnary.actualUnary_slot_finite adaptiveBaseFamily i z

/-- The exact integral class table of the actual fibres. -/
theorem adaptiveUnaryFamily_class_card (i z : Fin 4) (B : Λ) :
    Nat.card {a : adaptiveUnaryFamily.moduli i z // adaptiveUnaryFamily.relClass i z a = B} =
      AdaptiveUnary.actualUnaryClassTable i z B :=
  AdaptiveUnary.class_card_actualUnaryClassTable adaptiveBaseFamily i z B

/-- Positive control: the Maslov-four top-to-minimum fibre has three actual configurations. -/
theorem adaptiveUnaryFamily_card_three_zero : Nat.card (adaptiveUnaryFamily.moduli 3 0) = 3 :=
  AdaptiveUnary.completeHighUnary_card adaptiveBaseFamily

open scoped Classical in
/-- The Maslov-four classes of the top-to-minimum fibre: one configuration each in
`b₁ + b₀`, `b₁ + b₁`, `b₂ + b₁`, none in any other class. -/
theorem adaptiveUnaryFamily_three_zero_class_card (B : Λ) :
    Nat.card {a : adaptiveUnaryFamily.moduli 3 0 // adaptiveUnaryFamily.relClass 3 0 a = B} =
      if trineDiagonalBasis 1 + trineDiagonalBasis 0 = B ∨
          trineDiagonalBasis 1 + trineDiagonalBasis 1 = B ∨
          trineDiagonalBasis 2 + trineDiagonalBasis 1 = B then 1 else 0 :=
  AdaptiveUnary.completeHighUnary_class_card adaptiveBaseFamily B

/-- The integral count of the family is the project's complete adapted unary count. -/
theorem adaptiveUnaryFamily_integralClassCount (i z : Fin 4) :
    adaptiveUnaryFamily.integralClassCount adaptiveUnaryFamily_finiteFibres i z =
      AdaptiveMinimum.actualUnaryCount adaptiveBaseFamily i z := by
  apply AddMonoidAlgebra.coeff_injective
  ext B
  rw [MapFamily.integralClassCount_coeff, AdaptiveMinimum.actualUnaryCount_coeff,
    adaptiveUnaryFamily_class_card]

/-- The solution index of the adapted family (the clause `UnaryFamilyIndex`). -/
theorem adaptiveUnaryFamily_index (i z : Fin 4) (u : adaptiveUnaryFamily.moduli i z) :
    0 ≤ trineRelativeMaslov (adaptiveUnaryFamily.relClass i z u) ∧
      trinePearlDegree z + trineRelativeMaslov (adaptiveUnaryFamily.relClass i z u) =
        trinePearlDegree i + 1 := by
  rcases u with a | ⟨n, s, hs⟩
  · change 0 ≤ trineRelativeMaslov 0 ∧ trinePearlDegree z + trineRelativeMaslov 0 =
      trinePearlDegree i + 1
    rw [map_zero]
    have h : (i : ℕ) + 1 = z := a.property
    change (0 : ℤ) ≤ 0 ∧ ((z : ℕ) : ℤ) + 0 = ((i : ℕ) : ℤ) + 1
    omega
  · change 0 ≤ trineRelativeMaslov s.relClass ∧
      trinePearlDegree z + trineRelativeMaslov s.relClass = trinePearlDegree i + 1
    have hd := s.expectedDimension_eq
    rw [hs] at hd
    change (0 : ℤ) = ((z : ℕ) : ℤ) + trineRelativeMaslov s.relClass - ((i : ℕ) : ℤ) - 1 at hd
    have hμ := s.two_mul_length_le_maslov
    have hn : (0 : ℤ) ≤ 2 * ((n + 1 : ℕ) : ℤ) := by positivity
    change 0 ≤ trineRelativeMaslov s.relClass ∧
      ((z : ℕ) : ℤ) + trineRelativeMaslov s.relClass = ((i : ℕ) : ℤ) + 1
    exact ⟨hn.trans hμ, by linarith⟩

section Weights

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

/-- The weight relation kills the sum of the three Maslov-two diagonal classes. -/
theorem weightSpecialization_diagonalClassSum (hq : ∑ i, ((q i : k)⁻¹) = 0) :
    weightSpecialization β.evaluate.toAddMonoidHom AdaptiveMinimum.diagonalClassSum = 0 := by
  have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) 1)
    (AdaptiveMinimum.diagonalClassSum_weight_zero β hq)
  change LaurentPolynomial.eval₂ (RingHom.id k) 1
    (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      AdaptiveMinimum.diagonalClassSum) = _ at he
  simpa only [← RingHom.comp_apply, evalOne_comp_weightedLaurentSpecialization, map_zero]
    using he

/-- **Weighted vanishing.** Every weighted entry of the actual adapted unary count vanishes,
for every admissible weight triple. -/
theorem adaptiveUnary_weightedCount_eq_zero (hq : ∑ i, ((q i : k)⁻¹) = 0) (i z : Fin 4) :
    weightedUnaryCount adaptiveUnaryFamily adaptiveUnaryFamily_finiteFibres
      β.evaluate.toAddMonoidHom i z = 0 := by
  change weightSpecialization _ (adaptiveUnaryFamily.integralClassCount _ i z) = 0
  rw [adaptiveUnaryFamily_integralClassCount]
  exact AdaptiveMinimum.actualUnaryCount_map_eq_zero adaptiveBaseFamily _
    (weightSpecialization_diagonalClassSum β hq) i z

/-- **The unit survives** in the actual adapted count, for every admissible weight triple. -/
theorem adaptiveUnit_survives (hq : ∑ i, ((q i : k)⁻¹) = 0) :
    countedPearlMap (weightedUnaryCount adaptiveUnaryFamily adaptiveUnaryFamily_finiteFibres
        β.evaluate.toAddMonoidHom) (Finsupp.single 0 1) = 0 ∧
      (∀ x, countedPearlMap (weightedUnaryCount adaptiveUnaryFamily
        adaptiveUnaryFamily_finiteFibres β.evaluate.toAddMonoidHom) x 0 = 0) ∧
      (Finsupp.single (0 : Fin 4) (1 : k)) 0 = 1 :=
  unitClass_survives _ (fun z ↦ adaptiveUnary_weightedCount_eq_zero β hq 0 z)
    (fun i ↦ adaptiveUnary_weightedCount_eq_zero β hq i 0)

end Weights

/-- The count complex of the actual adapted family is the canonical trine complex. -/
theorem adaptiveUnaryPearlComplex_eq_canonical (qK : Fin 3 → Kˣ)
    (hq : ∑ i, ((qK i : K)⁻¹) = 0) :
    unaryPearlComplex adaptiveUnaryFamily adaptiveUnaryFamily_finiteFibres
        (localTrineLift qK hq).evaluate.toAddMonoidHom (fun i : Fin 4 ↦ (trinePearlDegree i : ZMod 2))
        (adaptiveUnary_weightedCount_eq_zero (localTrineLift qK hq) hq) =
      trineCanonicalComplex :=
  vanishingUnaryCountComplex_congr _
    (funext₂ fun i z ↦ adaptiveUnary_weightedCount_eq_zero (localTrineLift qK hq) hq i z) _ _

section Realization

/-- All actual unbroken unary configurations of the adapted datum from output `z` to
input `i`: complete trajectories modulo translation, and pearl strings of every length and
class. -/
abbrev AdaptiveUnaryConfiguration (i z : Fin 4) :=
  Quotient (CompleteTrajectory.translationSetoid trineAdaptiveField (trineShearMorsePoint z)
    (trineShearMorsePoint i)) ⊕
    Σ n : ℕ, AdaptiveUnary.String i z n

namespace AdaptiveUnaryConfiguration

variable {i z : Fin 4}

/-- The actual integral class. -/
@[expose] def relClass : AdaptiveUnaryConfiguration i z → Λ :=
  Sum.elim (fun _ ↦ 0) (fun a ↦ a.2.relClass)

/-- The expected dimension in the ordinary cohomological grading. -/
@[expose] def expectedDimension (c : AdaptiveUnaryConfiguration i z) : ℤ :=
  trinePearlDegree z - trinePearlDegree i + trineRelativeMaslov c.relClass - 1

end AdaptiveUnaryConfiguration

/-- The pure part is the literal translation quotient in expected dimension zero. -/
@[expose] def adaptivePureRealization (i z : Fin 4) :
    {_a : AdaptiveUnary.PureUnary i z // i.val + 1 = z.val} ≃
      {c : Quotient (CompleteTrajectory.translationSetoid trineAdaptiveField (trineShearMorsePoint z)
    (trineShearMorsePoint i)) //
        AdaptiveUnaryConfiguration.expectedDimension
          (Sum.inl c : AdaptiveUnaryConfiguration i z) = 0} :=
  Equiv.subtypeEquivRight fun c ↦ by
    change _ ↔ trinePearlDegree z - trinePearlDegree i + trineRelativeMaslov 0 - 1 = 0
    rw [map_zero]
    change i.val + 1 = z.val ↔ ((z.val : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) + 0 - 1 = 0
    omega

/-- The positive part is literally the string locus of expected dimension zero. -/
@[expose] def adaptivePositiveRealization (i z : Fin 4) :
    AdaptiveUnary.RigidFibre i z ≃
      {a : Σ n : ℕ, AdaptiveUnary.String i z n //
        AdaptiveUnaryConfiguration.expectedDimension
          (Sum.inr a : AdaptiveUnaryConfiguration i z) = 0} where
  toFun a := ⟨⟨a.1, a.2.val⟩, by
    have h := a.2.val.expectedDimension_eq
    rw [a.2.property] at h
    change ((z.val : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) + trineRelativeMaslov a.2.val.relClass - 1 = 0
    linarith⟩
  invFun a := ⟨a.val.1, a.val.2, by
    have h := a.property
    change ((z.val : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) + trineRelativeMaslov a.val.2.relClass - 1 = 0
      at h
    rw [AdaptiveUnary.String.expectedDimension_eq]
    linarith⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Realization.** The counted adapted family is the expected-dimension-zero locus of the
whole actual unary configuration space. -/
@[expose] def adaptiveUnaryRealization (i z : Fin 4) :
    adaptiveUnaryFamily.moduli i z ≃
      {c : AdaptiveUnaryConfiguration i z // c.expectedDimension = 0} :=
  (Equiv.sumCongr (adaptivePureRealization i z) (adaptivePositiveRealization i z)).trans
    (Equiv.subtypeSum (p := fun c : AdaptiveUnaryConfiguration i z ↦
      c.expectedDimension = 0)).symm

/-- The realization preserves the integral class. -/
theorem adaptiveUnaryRealization_relClass (i z : Fin 4) (u : adaptiveUnaryFamily.moduli i z) :
    (adaptiveUnaryRealization i z u).val.relClass = adaptiveUnaryFamily.relClass i z u := by
  rcases u with a | a
  · rfl
  · rfl

/-- The realization sends each counted string to the same actual string (same marked
`J₀`-disc orbits, evaluations, flow times, half-trajectories and labels). -/
theorem adaptiveUnaryRealization_inr (i z : Fin 4) (a : AdaptiveUnary.RigidFibre i z) :
    adaptiveUnaryRealization i z (Sum.inr a) =
      ⟨Sum.inr ⟨a.1, a.2.val⟩, (adaptivePositiveRealization i z a).property⟩ :=
  rfl

end Realization

/-- **Gate 6 interface, adapted datum (unconditional).** The sheared trine Morse function
with the explicit adapted field (an adapted pseudo-gradient, labels of index `0,1,2,3`), at
`J₀`, has an actual unary pearl family realized as the expected-dimension-zero locus of its
actual configurations, with finite fibres; for every admissible weight triple its whole
weighted count vanishes and the unit `e₀` with `λ = (· 0)` is a surviving even class. -/
theorem adaptiveTrine_unitClass :
    IsAdaptedPseudoGradient trineShearMorseFunction trineAdaptiveField ∧
      (∀ j : Fin 4, manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction
        (trineShearMorsePoint j) = j) ∧
      (∀ i z, Nonempty (adaptiveUnaryFamily.moduli i z ≃
        {c : AdaptiveUnaryConfiguration i z // c.expectedDimension = 0})) ∧
      ∃ hf : adaptiveUnaryFamily.FiniteFibres,
        ∀ (qK : Fin 3 → Kˣ) (hq : ∑ i, ((qK i : K)⁻¹) = 0),
          (∀ i z, weightedUnaryCount adaptiveUnaryFamily hf
            (localTrineLift qK hq).evaluate.toAddMonoidHom i z = 0) ∧
          countedPearlMap (weightedUnaryCount adaptiveUnaryFamily hf
            (localTrineLift qK hq).evaluate.toAddMonoidHom) (Finsupp.single 0 1) = 0 ∧
          (∀ x, countedPearlMap (weightedUnaryCount adaptiveUnaryFamily hf
            (localTrineLift qK hq).evaluate.toAddMonoidHom) x 0 = 0) ∧
          (Finsupp.single (0 : Fin 4) (1 : K)) 0 = 1 :=
  ⟨trineAdaptiveField_adapted, trineShearMorsePoint_index,
    fun i z ↦ ⟨adaptiveUnaryRealization i z⟩, adaptiveUnaryFamily_finiteFibres,
    fun qK hq ↦ ⟨adaptiveUnary_weightedCount_eq_zero (localTrineLift qK hq) hq,
      adaptiveUnit_survives (localTrineLift qK hq) hq⟩⟩

/-- The rest of the adapted Morse datum: Morse–Smale, the critical points are exactly the four
labels, and the field is the negative gradient of the function for a smooth metric. -/
theorem adaptiveTrine_datum :
    trineAdaptiveField_adapted.IsMorseSmale ∧
      criticalPoints 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction = range trineShearMorsePoint ∧
      ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
          (fun q : TrineLevel ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q),
        letI : Bundle.RiemannianBundle (fun q : TrineLevel ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :=
          ⟨g.toRiemannianMetric⟩
        ∀ q, -Manifold.mgradient 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction q = trineAdaptiveField q :=
  ⟨trineAdaptiveField_morseSmale, trineShearMorseFunction_criticalPoints,
    AdaptiveUnary.trineAdaptiveField_exists_metric⟩

end JainFirst.Unconditional.OrdinaryPearl
