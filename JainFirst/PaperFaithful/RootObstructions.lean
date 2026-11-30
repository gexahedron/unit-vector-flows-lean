module

public import JainFirst.PaperFaithful.ClassesDomains
public import JainFirst.PaperFaithful.CO.Smith
public import JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.PaperFaithful.CO.Smith
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Tests against source assertions on unrelated maps

These counterexamples do not contradict the cited papers. They show exactly why
the raw linear maps and finite count presentations in the lower lanes cannot, without
geometric source realization, be the domain of a universal literature assertion.
All counterexample coefficient and graph domains are inhabited.
-/

public noncomputable section

open LinearMap

namespace JainFirst.PaperFaithful

section Smith

variable {k Q B H : Type} [Field k]
  [AddCommGroup Q] [Module k Q] [AddCommGroup B] [Module k B]
  [AddCommGroup H] [Module k H]

/-- AD09: once native completed CO is injective, the native subspace-transfer
predicate is equivalent to injectivity of native restricted CO. Calling the former
a source theorem does not prove the source/native identification. -/
theorem smithCTransfer_iff_injective_of_completed_injective
    (completed : Q →ₗ[k] B) (co : Q →ₗ[k] H)
    (hcompleted : Function.Injective completed) :
    CO.SmithCTransfer completed co ↔ Function.Injective co := by
  constructor
  · exact fun h ↦ CO.injective_of_smithCTransfer completed co h hcompleted
  · intro h V _
    exact h.comp V.injective_subtype

/-- AD09: the bare source-transfer schema on arbitrary linear maps is false,
already on one-dimensional nonzero spaces. The missing source-realization hypotheses
are mathematical restrictions, rather than cosmetic names for arrows. -/
theorem not_smithCTransfer_id_zero :
    ¬ CO.SmithCTransfer (LinearMap.id : k →ₗ[k] k) (0 : k →ₗ[k] k) := by
  intro h
  have hi := CO.injective_of_smithCTransfer (LinearMap.id : k →ₗ[k] k)
    (0 : k →ₗ[k] k) h Function.injective_id
  exact one_ne_zero (hi (show (0 : k →ₗ[k] k) 1 = (0 : k →ₗ[k] k) 0 by simp))

end Smith

section Special

variable (k : Type) [Field k]

private theorem zeroHomology_nontrivial :
    Nontrivial ((0 : Module.End k k).homology (by simp)) := by
  let d : Module.End k k := 0
  have hd : d ∘ₗ d = 0 := by simp [d]
  let z : ker d := ⟨1, by simp [d]⟩
  have hz : d.homologyπ hd z ≠ 0 := by
    intro hz
    have hm := (homologyπ_eq_zero_iff d hd z).mp hz
    obtain ⟨x, hx⟩ := hm
    exact zero_ne_one (show (0 : k) = 1 from hx)
  exact nontrivial_of_ne _ _ hz

/-- AD11: the bare special-map source assertion is false for an arbitrary supplied
chain map, even with square-zero differential, finite rank and nonzero homology.
The special source pearl map and its native identification must be specified. -/
theorem not_specialZeroMap_bijective :
    ¬ Function.Bijective (homologyMap (0 : k →ₗ[k] k)
      (show (0 : Module.End k k) ∘ₗ 0 = 0 by simp)
      (show (0 : Module.End k k) ∘ₗ 0 = 0 by simp) (by simp)) := by
  let := zeroHomology_nontrivial k
  have hd : (0 : Module.End k k) ∘ₗ (0 : Module.End k k) = (0 : Module.End k k) := by
    simp
  change ¬ Function.Bijective (homologyMap (0 : Module.End k k) hd hd (by simp))
  rw [homologyMap_zero (0 : Module.End k k) (0 : Module.End k k)]
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne ((0 : Module.End k k).homology hd)
  exact hab (h.injective (by simp))

/-- AD11/LI08: source and comparison bijectivity alone do not determine the native
map. This is a nonzero one-dimensional example with all differentials zero.
The missing naturality square is a separate, necessary hypothesis. -/
theorem sourceBijections_do_not_determine_nativeMap :
    ∃ p s f : k →ₗ[k] k,
      Function.Bijective p ∧ Function.Bijective s ∧ ¬ Function.Bijective f ∧
        ∀ h : k →ₗ[k] k,
          f ∘ₗ p - s ≠ (0 : Module.End k k) ∘ₗ h + h ∘ₗ 0 := by
  refine ⟨LinearMap.id, LinearMap.id, 0, Function.bijective_id,
    Function.bijective_id, ?_, ?_⟩
  · intro h
    exact one_ne_zero
      (h.injective (show (0 : k →ₗ[k] k) 1 = (0 : k →ₗ[k] k) 0 by simp))
  · intro h he
    have hx := congrArg (fun f : k →ₗ[k] k ↦ f 1) he
    simp at hx

end Special

section UnrestrictedSquare

variable {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- AD11: without a specified geometric source map, the lower existential special
square is equivalent to the desired native bijectivity itself. The reverse direction
chooses the native source complex, identity comparison, native map as the alleged
special map, and zero homotopy. This is a diagnostic theorem, not an assumption of
the root. It explains why source realization must restrict that existential. -/
theorem unrestrictedSpecialSquare_iff_bijective
    (dA : Module.End R A) (dB : Module.End R B)
    (hdA : dA ∘ₗ dA = 0) (hdB : dB ∘ₗ dB = 0)
    (f : A →ₗ[R] B) (hf : f ∘ₗ dA = dB ∘ₗ f) :
    (∃ (P : Type) (iP : AddCommGroup P), letI := iP
      ∃ mP : Module R P, letI := mP
      ∃ (dP : Module.End R P) (hdP : dP ∘ₗ dP = 0)
        (p : P →ₗ[R] A) (s h : P →ₗ[R] B)
        (hp : p ∘ₗ dP = dA ∘ₗ p) (hs : s ∘ₗ dP = dB ∘ₗ s),
        f ∘ₗ p - s = dB ∘ₗ h + h ∘ₗ dP ∧
          Function.Bijective (homologyMap p hdP hdA hp) ∧
          Function.Bijective (homologyMap s hdP hdB hs)) ↔
      Function.Bijective (homologyMap f hdA hdB hf) := by
  constructor
  · rintro ⟨P, iP, mP, dP, hdP, p, s, h, hp, hs, hnat, hpqi, hsqi⟩
    let := iP
    let := mP
    exact CO.homologyMap_bijective_of_comparison_homotopy dP dA dB hdP hdA hdB
      p s f h hp hs hf hnat hpqi hsqi
  · intro h
    refine ⟨A, inferInstance, inferInstance, dA, hdA, LinearMap.id, f, 0,
      ?_, hf, ?_, ?_, h⟩
    · simp
    · simp
    · rw [homologyMap_id]
      exact Function.bijective_id

end UnrestrictedSquare

section Coefficients

variable (k : Type) [Field k] [CharP k 2]

/-- AD10: the characteristic-zero complex coefficient theory cannot be specialized
to the graph field by a unital scalar homomorphism. Ritter--Smith's source coefficient
restriction therefore needs an integral/mod-two count construction, not this base change. -/
theorem no_complex_scalar_specialization : ¬ Nonempty (ℂ →+* k) := by
  rintro ⟨f⟩
  have he : f (2 : ℂ) = f 0 := by
    rw [map_ofNat, map_zero]
    exact CharP.cast_eq_zero k 2
  have hz := f.injective he
  norm_num at hz

/-- AD10: the same obstruction applies to any algebra over the source complex field,
including a complex Novikov coefficient algebra. This does not rule out constructing
an integral or characteristic-two model before changing coefficients. -/
theorem no_complexAlgebra_scalar_specialization {S : Type} [CommRing S] [Algebra ℂ S] :
    ¬ Nonempty (S →+* k) := by
  rintro ⟨f⟩
  exact no_complex_scalar_specialization k ⟨f.comp (algebraMap ℂ S)⟩

end Coefficients

end JainFirst.PaperFaithful
