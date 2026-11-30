module

public import JainFirst.Floer.CompatibleStructureBlend

/-! Exact compatible structure gluing on relatively open source covers. -/

public noncomputable section

open Bundle Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- The compatible Cayley coordinates determine the entire smooth structure. -/
theorem compatibleStructure_eq_of_cayley_eq [FiniteDimensional ℝ E] (h₀ : form.Compatible J₀)
    {J J' : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J) (hJ' : form.Compatible J')
    (he : ∀ x, (J₀.almostComplexStructureAt x).cayley (J.almostComplexStructureAt x) =
      (J₀.almostComplexStructureAt x).cayley (J'.almostComplexStructureAt x)) : J = J' :=
  SmoothAlmostComplexStructure.ext_almostComplexStructureAt fun x ↦
    (h₀.compatibleAt x).eq_of_cayley_eq (hJ.compatibleAt x).tames (hJ'.compatibleAt x).tames (he x)

/-- A subordinate Cayley blend agrees exactly with a common structure on its active support. -/
theorem compatibleStructureBlend_eq_of_support [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (h₀ : form.Compatible J₀) (J : ι → SmoothAlmostComplexStructure I M)
    (hJ : ∀ i, form.Compatible (J i)) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {K : SmoothAlmostComplexStructure I M} (hK : form.Compatible K)
    (h : ∀ i, a i ≠ 0 → J i = K) : compatibleStructureBlend h₀ J hJ a ha hs = K := by
  apply compatibleStructure_eq_of_cayley_eq h₀ (compatibleStructureBlend_compatible h₀ J hJ a ha hs) hK
  intro x
  let C := (J₀.almostComplexStructureAt x).cayley (K.almostComplexStructureAt x)
  rw [compatibleStructureBlend_cayley]
  calc
    _ = ∑ i, a i • C := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = 0
      · rw [hi, zero_smul, zero_smul]
      · rw [h i hi]
    _ = C := by rw [← Finset.sum_smul, hs, one_smul]

/-- Glue compatible fields with exact agreement on their actual overlaps. The joint
smoothness is local to a relatively open image cover of the source. -/
theorem glueCompatibleStructureFamily {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type*} {S : Set A} (U : ι → Set A) (hsub : ∀ i, U i ⊆ S)
    (hopen : ∀ i, IsOpen {a : S | a.val ∈ U i}) (hcover : S ⊆ ⋃ i, U i)
    (h₀ : form.Compatible J₀) (J : ι → A → SmoothAlmostComplexStructure I M)
    (hcomp : ∀ i a, a ∈ U i → form.Compatible (J i a))
    (hsmooth : ∀ i, ContMDiffOn (𝓘(ℝ, A).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J i p.1).toEndomorphism p.2)) (U i ×ˢ univ))
    (hmatch : ∀ i j a, a ∈ U i → a ∈ U j → J i a = J j a) :
    ∃ K : A → SmoothAlmostComplexStructure I M,
      (∀ a, form.Compatible (K a)) ∧
      ContMDiffOn (𝓘(ℝ, A).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          p.2 ((K p.1).toEndomorphism p.2)) (S ×ˢ univ) ∧
      ∀ i, EqOn K (J i) (U i) := by
  classical
  let K (a : A) := if ha : a ∈ S then J (mem_iUnion.mp (hcover ha)).choose a else J₀
  have heq (i : ι) {a : A} (ha : a ∈ U i) : K a = J i a := by
    dsimp only [K]
    rw [dite_eq_left (hsub i ha)]
    exact hmatch _ i a (mem_iUnion.mp (hcover (hsub i ha))).choose_spec ha
  refine ⟨K, ?_, ?_, fun i _ ha ↦ heq i ha⟩
  · intro a
    by_cases ha : a ∈ S
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ha)
      rw [heq i hi]
      exact hcomp i a hi
    · dsimp only [K]
      rw [dite_eq_right ha]
      exact h₀
  · apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hp.1)
    obtain ⟨V, hV, hE⟩ := isOpen_induced_iff.mp (hopen i)
    have hViff (a : S) : a.val ∈ V ↔ a.val ∈ U i := Set.ext_iff.mp hE a
    have hset : (S ×ˢ (univ : Set M)) ∩ (V ×ˢ univ) = U i ×ˢ univ := by
      ext q
      constructor
      · rintro ⟨hS, hU⟩
        exact ⟨(hViff ⟨q.1, hS.1⟩).mp hU.1, hS.2⟩
      · intro hU
        exact ⟨⟨hsub i hU.1, hU.2⟩, ⟨(hViff ⟨q.1, hsub i hU.1⟩).mpr hU.1, hU.2⟩⟩
    refine ⟨V ×ˢ univ, hV.prod isOpen_univ, ⟨(hViff ⟨p.1, hp.1⟩).mpr hi, hp.2⟩, ?_⟩
    rw [hset]
    exact (hsmooth i).congr (fun q hq ↦ by rw [heq i hq.1])

end JainFirst.Floer

