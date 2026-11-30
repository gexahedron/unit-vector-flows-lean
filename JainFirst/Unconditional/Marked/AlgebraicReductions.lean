module

public import JainFirst.PaperFaithful.ClassesComparison
public import JainFirst.PaperFaithful.CO2.UnitHomotopies
public import JainFirst.ClosedOpenGeneration
import all JainFirst.PaperFaithful.CO.Smith
import all JainFirst.PaperFaithful.CO.Comparison
import all JainFirst.Floer.V4.Envelope
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Pure linear-algebra reductions of the Gate 8 comparison fields

Every statement here is about arbitrary linear maps, arbitrary A∞ categories and arbitrary
parity functors. Nothing geometric is constructed and no count is supplied. The theorems
identify the exact content of the existential fields of
`PaperFaithful.CountedComparisonAcceptance` that are not counts:

* `pairings_iff_surjective`: with an injective closed–open map on a finite-dimensional
  quantum source, the two existential pairings with separation on the image and adjointness
  exist **iff** the open–closed map is surjective.
* `exists_annulus_iff_range_le`: an annulus map with the displayed Cardy equation exists
  **iff** the length-zero closed–open image of every open–closed class lies in the image of
  two-sided bar evaluation through the generator.
* `smithCTransfer_of_injective`: the Smith-C subspace rule holds whenever the restricted map
  is injective (no hypothesis on the completed map).
* `unitPreservingHomotopy_of_source_units`: unit preservation of a functor does not depend
  on the choice of cohomological units of the source.
* `exists_unitAction_homotopy_of_cohomologous`: a cochain cohomologous to a cohomological
  unit acts as the identity up to an explicit all-cochain homotopy.
* `specialTail_of_bijective`: the special-map tail follows from bijectivity of the functor's
  own torus cohomology map.

These are reductions; they do not discharge any geometric field.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section LinearAlgebra

variable {k : Type*} [Field k]

/-- Lifting through a linear map whose range contains the range of the target map. -/
theorem exists_comp_eq_of_range_le {A B H : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup H] [Module k H]
    (g : A →ₗ[k] B) (f : H →ₗ[k] B) (h : LinearMap.range f ≤ LinearMap.range g) :
    ∃ l : H →ₗ[k] A, g ∘ₗ l = f := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective g.rangeRestrict
    (LinearMap.range_rangeRestrict g)
  let f' : H →ₗ[k] LinearMap.range g := f.codRestrict (LinearMap.range g) fun x ↦ h ⟨x, rfl⟩
  refine ⟨s ∘ₗ f', ?_⟩
  apply LinearMap.ext
  intro x
  have hx := congrArg Subtype.val (LinearMap.congr_fun hs (f' x))
  simpa [f'] using hx

/-- The lifting criterion is also necessary. -/
theorem exists_comp_eq_iff_range_le {A B H : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup H] [Module k H]
    (g : A →ₗ[k] B) (f : H →ₗ[k] B) :
    (∃ l : H →ₗ[k] A, g ∘ₗ l = f) ↔ LinearMap.range f ≤ LinearMap.range g := by
  refine ⟨?_, exists_comp_eq_of_range_le g f⟩
  rintro ⟨l, rfl⟩
  exact LinearMap.range_comp_le_range l g

variable {QH HH H : Type*} [AddCommGroup QH] [Module k QH]
  [AddCommGroup HH] [Module k HH] [AddCommGroup H] [Module k H]

/-- With an injective closed–open map and a surjective open–closed map, both pairings
exist. The quantum pairing is any perfect pairing of the finite-dimensional source; the
Hochschild pairing is defined on the closed–open image by adjointness and extended linearly. -/
theorem exists_pairings_of_surjective [FiniteDimensional k QH]
    (co : QH →ₗ[k] HH) (oc : H →ₗ[k] QH)
    (hco : Function.Injective co) (hoc : Function.Surjective oc) :
    ∃ (quantumPairing : QH ≃ₗ[k] Module.Dual k QH)
      (hochPairing : HH →ₗ[k] Module.Dual k H),
      Set.InjOn hochPairing (Set.range co) ∧
      ∀ q z, quantumPairing q (oc z) = hochPairing (co q) z := by
  let qp : QH ≃ₗ[k] Module.Dual k QH := (Module.finBasis k QH).toDualEquiv
  let e := LinearEquiv.ofInjective co hco
  let φ : LinearMap.range co →ₗ[k] Module.Dual k H :=
    oc.dualMap ∘ₗ qp.toLinearMap ∘ₗ e.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
  have hgco : ∀ q, g (co q) = oc.dualMap (qp q) := by
    intro q
    have h1 := LinearMap.congr_fun hg (e q)
    have h2 : e.symm (e q) = q := e.symm_apply_apply q
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, φ,
      LinearEquiv.coe_coe, h2] at h1
    simpa [e] using h1
  refine ⟨qp, g, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ h
    rw [hgco, hgco] at h
    rw [qp.injective (LinearMap.dualMap_injective_of_surjective hoc h)]
  · intro q z
    rw [hgco]
    rfl

/-- The pairing conjuncts are exactly surjectivity of open–closed, once closed–open is
injective on a finite-dimensional quantum source. -/
theorem pairings_iff_surjective [FiniteDimensional k QH]
    (co : QH →ₗ[k] HH) (oc : H →ₗ[k] QH) (hco : Function.Injective co) :
    (∃ (quantumPairing : QH ≃ₗ[k] Module.Dual k QH)
      (hochPairing : HH →ₗ[k] Module.Dual k H),
      Set.InjOn hochPairing (Set.range co) ∧
      ∀ q z, quantumPairing q (oc z) = hochPairing (co q) z) ↔
      Function.Surjective oc := by
  refine ⟨?_, exists_pairings_of_surjective co oc hco⟩
  rintro ⟨qp, hp, hpair, hadj⟩
  have hinj : Function.Injective (hp ∘ₗ co) := by
    intro a b hab
    exact hco (hpair ⟨a, rfl⟩ ⟨b, rfl⟩ hab)
  exact openClosed_surjective_of_closedOpen_injective oc co qp hp hadj hinj

end LinearAlgebra

/-- The Smith-C subspace rule holds as soon as the restricted map is injective. -/
theorem smithCTransfer_of_injective {k QH B HH : Type} [Field k]
    [AddCommGroup QH] [Module k QH] [AddCommGroup B] [Module k B]
    [AddCommGroup HH] [Module k HH]
    (completed : QH →ₗ[k] B) (co : QH →ₗ[k] HH) (h : Function.Injective co) :
    CO.SmithCTransfer completed co :=
  fun V _ ↦ h.comp V.injective_subtype

section Annulus

variable {k : Type} [Field k] [CharP k 2] {O : Type}
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q) (T : O)
  {QH H : Type} [AddCommGroup QH] [Module k QH] [AddCommGroup H] [Module k H]

/-- The annulus field of the counted acceptance is exactly an image containment: the
length-zero closed–open class of every open–closed output is a two-sided bar evaluation
through the generator `T`. The annulus is then any linear lift. -/
theorem exists_annulus_iff_range_le (coZero : ∀ X, QH →ₗ[k] C.HomCohomology X X)
    (oc : H →ₗ[k] QH) :
    (∃ annulus : ∀ X, H →ₗ[k] TwoSidedBar.HomologyZero C X T X,
      ∀ X z, (TwoSidedBar.evaluateHomology C X T X (annulus X z)).val = coZero X (oc z)) ↔
      ∀ X, LinearMap.range (coZero X ∘ₗ oc) ≤
        LinearMap.range ((C.HomCohomologyZero X X).subtype ∘ₗ
          TwoSidedBar.evaluateHomology C X T X) := by
  constructor
  · rintro ⟨annulus, h⟩ X
    rw [← (exists_comp_eq_iff_range_le _ _)]
    refine ⟨annulus X, ?_⟩
    apply LinearMap.ext
    intro z
    exact h X z
  · intro h
    choose annulus hann using fun X ↦ exists_comp_eq_of_range_le _ _ (h X)
    refine ⟨annulus, fun X z ↦ ?_⟩
    exact LinearMap.congr_fun (hann X) z

end Annulus

section Units

universe u v u' v' w

variable {k : Type w} [Field k] [CharP k 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}

/-- Two families of cohomological units have cohomologous cycles. -/
theorem cohomologicalUnits_sub_mem_range (C : AInfinityCategory Q)
    (U U' : C.CohomologicalUnits) (X : O) :
    (U.cycle X : Q.hom X X) - U'.cycle X ∈ LinearMap.range (C.m.differential X X) := by
  have h1 := U.left X X (U'.cycle X)
  have h2 := U'.right X X (U.cycle X)
  have h := Submodule.sub_mem _ h1 h2
  convert h using 1
  abel

/-- Unit preservation up to homotopy does not depend on the source cohomological units. -/
theorem unitPreservingHomotopy_of_source_units (C : AInfinityCategory Q)
    (D : AInfinityCategory Q') (F : C.ParityFunctor D) (U U' : C.CohomologicalUnits)
    (V : D.CohomologicalUnits) (h : V4.UnitPreservingHomotopy C D F U V) :
    V4.UnitPreservingHomotopy C D F U' V := by
  intro X
  obtain ⟨b, hb⟩ := h X
  obtain ⟨c, hc⟩ := cohomologicalUnits_sub_mem_range C U' U X
  refine ⟨b + F.component.first X X c, ?_⟩
  rw [map_add, hb, ← F.chain, hc, map_sub]
  abel

/-- A cochain cohomologous to a cohomological unit acts on its endomorphism complex as the
identity up to an explicit all-cochain homotopy. -/
theorem exists_unitAction_homotopy_of_cohomologous (D : AInfinityCategory Q')
    (V : D.CohomologicalUnits) (Y : O') (c : Q'.hom Y Y)
    (hc : c - (V.cycle Y : Q'.hom Y Y) ∈ LinearMap.range (D.m.differential Y Y)) :
    ∃ κ : Module.End k (Q'.hom Y Y), ∀ a,
      D.m.differential Y Y (κ a) + κ (D.m.differential Y Y a) =
        D.m.comp Y Y Y c a - a := by
  obtain ⟨b, hb⟩ := hc
  refine ⟨CO2.leftUnitHomotopy D V Y Y + D.m.comp Y Y Y b, fun a ↦ ?_⟩
  have hL := CO2.leftUnitHomotopy_equation D V Y Y a
  have hD := D.differential_comp Y Y Y b a
  have h2 : D.m.comp Y Y Y b (D.m.differential Y Y a) +
      D.m.comp Y Y Y b (D.m.differential Y Y a) = 0 := by
    rw [← two_smul k, CharTwo.two_eq_zero, zero_smul]
  simp only [LinearMap.add_apply, map_add]
  rw [hD, hb]
  have hsub : D.m.comp Y Y Y (c - (V.cycle Y : Q'.hom Y Y)) a =
      D.m.comp Y Y Y c a - D.m.comp Y Y Y (V.cycle Y) a := by
    rw [map_sub, LinearMap.sub_apply]
  rw [hsub]
  calc _ = (D.m.differential Y Y (CO2.leftUnitHomotopy D V Y Y a) +
        CO2.leftUnitHomotopy D V Y Y (D.m.differential Y Y a)) +
        (D.m.comp Y Y Y c a - D.m.comp Y Y Y (V.cycle Y) a) +
        (D.m.comp Y Y Y b (D.m.differential Y Y a) +
          D.m.comp Y Y Y b (D.m.differential Y Y a)) := by abel
    _ = _ := by rw [hL, h2]; abel

end Units

section Special

universe u' v'

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)
  {k : Type} [Field k] [CharP k 2]
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree)) (T : O)
  {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', 0} k O'} (B : ParityDGCategory Q')
  (F : C.ParityFunctor B.toAInfinity)

/-- The special-map tail of the counted acceptance from bijectivity of the functor's own
torus cohomology map, with `p = id`, `s = F₁` and `h = 0`. This is the Gate 9 field. -/
theorem specialTail_of_bijective (hF : Function.Bijective (F.cohomologyMap T T)) :
    ∃ (AP : Type) (iAP : AddCommGroup AP), letI := iAP
    ∃ mAP : Module k AP, letI := mAP
    ∃ (dp : Module.End k AP) (hd : dp ∘ₗ dp = 0)
      (p : AP →ₗ[k] (D.Generators T T →₀ k))
      (s h : AP →ₗ[k] Q'.hom (F.obj T) (F.obj T))
      (hp : p ∘ₗ dp = C.m.differential T T ∘ₗ p)
      (hs : s ∘ₗ dp = B.toAInfinity.m.differential _ _ ∘ₗ s),
      F.component.first T T ∘ₗ p - s =
        B.toAInfinity.m.differential _ _ ∘ₗ h + h ∘ₗ dp ∧
      Function.Bijective (homologyMap p hd (C.differential_sq T T) hp) ∧
      Function.Bijective (homologyMap s hd (B.toAInfinity.differential_sq _ _) hs) := by
  refine ⟨D.Generators T T →₀ k, inferInstance, inferInstance, C.m.differential T T,
    C.differential_sq T T, LinearMap.id, F.component.first T T, 0, by simp,
    LinearMap.ext (F.chain T T), by simp, ?_, hF⟩
  rw [homologyMap_id]
  exact Function.bijective_id

end Special

end JainFirst.Unconditional.Marked
