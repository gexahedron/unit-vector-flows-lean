module

public import JainFirst.PaperFaithful.FinalSpecial
public import JainFirst.PaperFaithful.RootObstructions
public import JainFirst.PaperFaithful.RootThetaObstruction
import all JainFirst.PaperFaithful.FinalSpecial
import all JainFirst.PaperFaithful.RootObstructions
import all JainFirst.PaperFaithful.CO.Smith
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Honesty checks for the final premise types

The repaired special square is satisfied, together with all its comparison
identities and curvature equations, in a model with nonbijective native map.
Thus it is not the unrestricted existential diagnosed in `RootObstructions`.
Only the separately stated source special-map assertion fails in that model.

The fixed incidence normalization determines the actual map on a specified basis.
Source transfer squares by themselves do not force native injectivity. The actual
counted PSS and source assertions still require same-map identification. These
tests explain precisely which pieces supply information, rather than claiming
independence or consistency of all analytic construction assumptions together.
-/

public noncomputable section

open LinearMap

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Special

variable (k : Type) [Field k] [CharP k 2]

omit [CharP k 2] in
/-- CE04/C30: every fixed product-Morse pearl module is nonzero, including
dimension zero. Its empty-subset generator is present independently of all counts. -/
theorem specialPearlModule_nontrivial (n : ℕ) : Nontrivial (SpecialPearlModule k n) := by
  change Nontrivial (Finset (Fin n) →₀ k)
  infer_instance

/-- AD11: a completely specified special datum for the countermodel. The source
pearl and curved mixed operators are zero; both comparisons and their reverses
are identities; the fixed special source count is zero. No field is an assertion. -/
def zeroSpecialPearlData : SpecialPearlData k k 0 (SpecialPearlModule k 0)
    (Module.End k (SpecialPearlModule k 0)) where
  pearlD := 0
  mixedD := 0
  phi := 0
  p := LinearMap.id
  pback := LinearMap.id
  hp := 0
  hA := 0
  output := LinearMap.id
  back := LinearMap.id
  hEnd := 0
  hB := 0
  naturality := 0

omit [CharP k 2] in
/-- AD11: the countermodel satisfies the exact pearl and curved mixed equations. -/
theorem zeroSpecialPearl_constructed :
    SpecialPearlConstructed (zeroSpecialPearlData k) 0 0 := by
  simp [SpecialPearlConstructed, zeroSpecialPearlData]

omit [CharP k 2] in
/-- AD05/AD11: all fixed comparison chain and inverse-homotopy equations also
hold in the countermodel; these comparisons are actual fixed identity maps. -/
theorem zeroSpecialPearl_comparisons :
    SpecialPearlComparisons (zeroSpecialPearlData k) 0 0 := by
  simp [SpecialPearlComparisons, specialPearlEndD, zeroSpecialPearlData,
    smithEndDifferential]
  constructor <;> rfl

omit [CharP k 2] in
/-- AD11/LI08: the repaired fixed naturality fragment holds for the native zero map. -/
theorem zeroSpecialPearl_square :
    FixedSpecialSquare (zeroSpecialPearlData k) 0 0 := by
  simp [FixedSpecialSquare, fixedSpecialMap, zeroSpecialPearlData]

omit [CharP k 2] in
private theorem zero_homologyMap_not_injective
    {A B : Type*} [AddCommGroup A] [Module k A] [Nontrivial A]
    [AddCommGroup B] [Module k B]
    (dB : Module.End k B) (hdB : dB ∘ₗ dB = 0) :
    ¬ Function.Injective (homologyMap (0 : A →ₗ[k] B)
      (show (0 : Module.End k A) ∘ₗ 0 = 0 by simp)
      hdB (by simp)) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hz := (homologyMap_injective_iff (0 : A →ₗ[k] B)
    (show (0 : Module.End k A) ∘ₗ 0 = 0 by simp)
    hdB (by simp)).mp h a
      (by simp) (by simp)
  obtain ⟨x, hx⟩ := hz
  exact ha (by simpa using hx.symm)

omit [CharP k 2] in
/-- AD11: unlike the unrestricted special-square existential, the revised fixed
square plus all comparison identities and operator equations does NOT imply native
homology bijectivity. This is a model on nonzero fixed product-Morse modules. -/
theorem fixedSpecialSquare_does_not_imply_bijective :
    SpecialPearlConstructed (zeroSpecialPearlData k) 0 0 ∧
    SpecialPearlComparisons (zeroSpecialPearlData k) 0 0 ∧
    FixedSpecialSquare (zeroSpecialPearlData k) 0 0 ∧
    ¬ Function.Bijective (homologyMap
      (0 : SpecialPearlModule k 0 →ₗ[k] Module.End k (SpecialPearlModule k 0))
      (show (0 : Module.End k (SpecialPearlModule k 0)) ∘ₗ 0 = 0 by simp)
      (show (0 : Module.End k (Module.End k (SpecialPearlModule k 0))) ∘ₗ 0 = 0 by simp)
      (by simp)) := by
  have := specialPearlModule_nontrivial k 0
  exact ⟨zeroSpecialPearl_constructed k, zeroSpecialPearl_comparisons k,
    zeroSpecialPearl_square k, fun h ↦ zero_homologyMap_not_injective k 0 (by simp) h.injective⟩

/-- LI07/AD11: precisely the separate source special-map assertion fails in the
countermodel. It cannot be inferred from chain equations or a commuting square. -/
theorem zeroSpecialPearl_not_sourceAssertion :
    ¬ SpecialPearlSourceAssertion (zeroSpecialPearlData k) 0 0 0 0
      (zeroSpecialPearl_constructed k) (zeroSpecialPearl_comparisons k) := by
  have := specialPearlModule_nontrivial k 0
  intro h
  change Function.Bijective (homologyMap (0 : SpecialPearlModule k 0 →ₗ[k]
    Module.End k (SpecialPearlModule k 0)) _ _ _) at h
  exact zero_homologyMap_not_injective k _ _ h.injective

end Special

section Incidence

variable {k I H Z : Type*} [Field k] [AddCommGroup H] [Module k H]
  [AddCommGroup Z] [Module k Z]

/-- AD08/C06/C35: a fixed chain-model equivalence and a fixed canonical incidence
map determine the ACTUAL map, not merely its rank or an existential isomorphism.
This is the field-discipline test for the normalization premise. -/
theorem fixedIncidenceComparison_determines_map (e : H ≃ₗ[k] Z)
    (canonical : (I →₀ k) →ₗ[k] Z) (f g : (I →₀ k) →ₗ[k] H)
    (hf : ∀ i, e (f (Finsupp.single i 1)) = canonical (Finsupp.single i 1))
    (hg : ∀ i, e (g (Finsupp.single i 1)) = canonical (Finsupp.single i 1)) : f = g := by
  apply Finsupp.basisSingleOne.ext
  intro i
  exact e.injective ((hf i).trans (hg i).symm)

/-- AD08: the fixed incidence equation rejects the zero-map replacement whenever
the canonical incidence map is injective and there is an actual incidence cell. -/
theorem zero_not_fixedIncidenceComparison [Nonempty I] (e : H ≃ₗ[k] Z)
    (canonical : (I →₀ k) →ₗ[k] Z) (hinj : Function.Injective canonical) :
    ¬ ∀ i, e ((0 : (I →₀ k) →ₗ[k] H) (Finsupp.single i 1)) =
      canonical (Finsupp.single i 1) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  have he : canonical (Finsupp.single i 1) = canonical 0 := by simpa using (h i).symm
  have hz := congrArg (fun f : I →₀ k ↦ f i) (hinj he)
  simp at hz

end Incidence

section Transfer

variable (k : Type) [Field k]

/-- AD09: even source transfer, injective completed comparison and both actual-map
squares can hold with noninjective native CO. The missing completed normalization
is substantive. Thus the source-comparison equations alone are not native injectivity
in a different notation. All carriers in this countermodel are nonzero. -/
theorem fixedSourceSquares_do_not_imply_native_injective :
    CO.SmithCTransfer (0 : k →ₗ[k] k) (0 : k →ₗ[k] k) ∧
    Function.Injective (LinearMap.id : k →ₗ[k] k) ∧
    (0 : k →ₗ[k] k) ∘ₗ LinearMap.id = LinearMap.id ∘ₗ (0 : k →ₗ[k] k) ∧
    ¬ Function.Injective (0 : k →ₗ[k] k) := by
  refine ⟨?_, Function.injective_id, by simp, ?_⟩
  · intro V hV
    exact hV
  · intro h
    exact one_ne_zero (h (show (0 : k →ₗ[k] k) 1 = (0 : k →ₗ[k] k) 0 by simp))

/-- AD05/AD07/LI08: fixed source and comparison bijections do not identify the
native map. This reuses the independently checked nonzero one-dimensional model. -/
theorem finalSourceAssertions_require_actual_naturality :
    ∃ p s f : k →ₗ[k] k,
      Function.Bijective p ∧ Function.Bijective s ∧ ¬ Function.Bijective f ∧
        ∀ h : k →ₗ[k] k,
          f ∘ₗ p - s ≠ (0 : Module.End k k) ∘ₗ h + h ∘ₗ 0 :=
  sourceBijections_do_not_determine_nativeMap k

end Transfer

end JainFirst.PaperFaithful
