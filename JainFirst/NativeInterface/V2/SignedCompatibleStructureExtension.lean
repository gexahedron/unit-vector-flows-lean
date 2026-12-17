module

public import JainFirst.NativeInterface.V2.SignedCoefficientExtension
public import JainFirst.Floer.LocallyFiniteCompatibleStructureSmooth
import all JainFirst.NativeInterface.V2.SignedCoefficientExtension

/-! Global signed extensions of compatible almost complex structures from
local signed representatives use a source-only Cayley blend. -/

open Bundle Filter Function Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {A E H M ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) {S : Set A} {U : ι → Set A}

namespace SignedSourcePartition

/-- Joint relative smoothness of the endomorphisms of a parameter family. -/
def SmoothSignedStructures (F : A → SmoothAlmostComplexStructure I M) (S : Set A) : Prop :=
  ContMDiffOn ((𝓘(ℝ,A)).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
    (fun q : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
      ((F q.1).toEndomorphism q.2)) (S ×ˢ univ)

private def compatibleInNeighborhood (P : SignedSourcePartition S U)
    (F : ι → A → SmoothAlmostComplexStructure I M) (hF : ∀ i a, σ.Compatible (F i a))
    (p : P.neighborhood) : SmoothAlmostComplexStructure I M :=
  Floer.locallyFiniteCompatibleStructureBlend h₀ (fun i (a : P.neighborhood) ↦ F i a.val)
    (fun i a ↦ hF i a.val) (fun i a ↦ P.weights i a) P.weights.nonneg
    (fun a ↦ P.weights.sum_eq_one (mem_univ a)) P.weights.locallyFinite.point_finite p

/-- The literal compatible source-only blend, equal to the reference outside its neighborhood. -/
def blendCompatible (P : SignedSourcePartition S U)
    (F : ι → A → SmoothAlmostComplexStructure I M) (hF : ∀ i a, σ.Compatible (F i a))
    (a : A) : SmoothAlmostComplexStructure I M := by
  classical
  exact if ha : a ∈ (P.neighborhood : Set A) then compatibleInNeighborhood h₀ P F hF ⟨a,ha⟩ else J₀

theorem blendCompatible_compatible (P : SignedSourcePartition S U)
    (F : ι → A → SmoothAlmostComplexStructure I M) (hF : ∀ i a, σ.Compatible (F i a))
    (a : A) : σ.Compatible (P.blendCompatible h₀ F hF a) := by
  classical
  by_cases ha : a ∈ (P.neighborhood : Set A)
  · rw [blendCompatible,dite_eq_left ha]
    apply Floer.locallyFiniteCompatibleStructureBlend_compatible
  · rw [blendCompatible,dite_eq_right ha]
    exact h₀

theorem blendCompatible_eq (P : SignedSourcePartition S U)
    (F : ι → A → SmoothAlmostComplexStructure I M) (hF : ∀ i a, σ.Compatible (F i a))
    {a : A} (ha : a ∈ S) {J : SmoothAlmostComplexStructure I M} (hJ : σ.Compatible J)
    (h : ∀ i, a ∈ U i → F i a = J) : P.blendCompatible h₀ F hF a = J := by
  classical
  have hw := P.covers ha
  rw [blendCompatible,dite_eq_left hw]
  unfold compatibleInNeighborhood
  apply Floer.locallyFiniteCompatibleStructureBlend_eq_of_support _ _ _ _ _ _ _ _ hJ
  intro i hi
  exact h i (P.subordinate i (subset_tsupport _ hi))

/-- Smoothness on all of the signed source follows from the partition's
topological support condition and joint relative local smoothness. -/
theorem blendCompatible_smooth (P : SignedSourcePartition S U)
    (F : ι → A → SmoothAlmostComplexStructure I M) (hF : ∀ i a, σ.Compatible (F i a))
    (hU : ∀ i, IsOpen (U i)) (hSmooth : ∀ i, SmoothSignedStructures (F i) (U i ∩ S)) :
    SmoothSignedStructures (P.blendCompatible h₀ F hF) S := by
  intro q hq
  let a₀ : P.neighborhood := ⟨q.1,P.covers hq.1⟩
  let c (z : A × M) : P.neighborhood := lift P.neighborhood a₀ z.1
  have hCS : ContMDiffAt ((𝓘(ℝ,A)).prod I) 𝓘(ℝ,A) ∞ c q :=
    (contMDiffAt_lift P.neighborhood a₀ a₀.property).comp q contMDiffAt_fst
  have hCVal (p : A × M) (hp : p ∈ S ×ˢ (univ : Set M)) : (c p).val = p.1 := by
    rw [show c p = ⟨p.1,P.covers hp.1⟩ from lift_of_mem _ _ (P.covers hp.1)]
  have hW (i : ι) :
      ContMDiffWithinAt ((𝓘(ℝ,A)).prod I) 𝓘(ℝ) ∞
        (fun p : A × M ↦ P.weights i (c p)) (S ×ˢ univ) q :=
    ((P.weights i).contMDiff.contMDiffAt.comp q hCS).contMDiffWithinAt
  have hFS (i : ι) (hi : c q ∈ tsupport (P.weights i)) :
      ContMDiffWithinAt ((𝓘(ℝ,A)).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
        (fun p : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
          ((F i (c p).val).toEndomorphism p.2)) (S ×ˢ univ) q := by
    have hUq : q.1 ∈ U i := hCVal q hq ▸ P.subordinate i hi
    have h := relativeSmoothWithinAt (q := q) (hU i) ⟨hUq,hq.1⟩ (hSmooth i)
    refine h.congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [hCVal p hp]
  have hBlend := Floer.locallyFiniteCompatibleStructureBlend_contMDiffWithinAt
    h₀ (fun i (a : P.neighborhood) ↦ F i a.val) (fun i a ↦ hF i a.val)
    (fun i a ↦ P.weights i a) P.weights.nonneg
    (fun a ↦ P.weights.sum_eq_one (mem_univ a)) P.weights.locallyFinite.point_finite hq
    (c := c) (b := Prod.snd) P.weights.locallyFinite.closure hCS.continuousAt.continuousWithinAt
    contMDiffAt_snd.contMDiffWithinAt (fun i _ ↦ hW i) hFS
  refine hBlend.congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [self_mem_nhdsWithin] with p hp
  simp only [blendCompatible,dite_eq_left (P.covers hp.1),c,lift_of_mem _ _ (P.covers hp.1),
    compatibleInNeighborhood]

end SignedSourcePartition

include h₀ in
/-- Extend a compatible almost complex family from the closed trace
throughout a signed source while preserving every trace value. -/
theorem exists_smoothSignedCompatibleStructure [FiniteDimensional ℝ A] {C : Set A}
    (hC : IsClosed C) (F : A → SmoothAlmostComplexStructure I M)
    (hLocal : ∀ p ∈ S ∩ C, ∃ (W : Set A) (g : A → SmoothAlmostComplexStructure I M),
      IsOpen W ∧ p ∈ W ∧
      (∀ a ∈ W ∩ S, σ.Compatible (g a)) ∧
      SignedSourcePartition.SmoothSignedStructures g (W ∩ S) ∧
      ∀ a ∈ W ∩ (S ∩ C), g a = F a) :
    ∃ g : A → SmoothAlmostComplexStructure I M,
      (∀ a, σ.Compatible (g a)) ∧ SignedSourcePartition.SmoothSignedStructures g S ∧
        ∀ a ∈ S ∩ C, g a = F a := by
  classical
  choose W g hW hPoint hComp hSmooth hAgree using fun p : ↥(S ∩ C) ↦ hLocal p.val p.property
  let U := SignedSourcePartition.closedTraceCover C W
  let G (i : Option ↥(S ∩ C)) (a : A) : SmoothAlmostComplexStructure I M :=
    if a ∈ U i ∩ S then i.elim J₀ (fun d ↦ g d a) else J₀
  have hOpen : ∀ i, IsOpen (U i) := SignedSourcePartition.closedTraceCover_isOpen hC hW
  have hValid (i : Option ↥(S ∩ C)) (a : A) : σ.Compatible (G i a) := by
    by_cases ha : a ∈ U i ∩ S
    · rw [show G i a = i.elim J₀ (fun d ↦ g d a) by exact ite_eq_left ha]
      cases i with
      | none => exact h₀
      | some d => exact hComp d a ha
    · rw [show G i a = J₀ by exact ite_eq_right ha]
      exact h₀
  obtain ⟨P⟩ := SignedSourcePartition.exists_subordinate S U hOpen
    (SignedSourcePartition.closedTraceCover_covers hPoint)
  refine ⟨P.blendCompatible h₀ G hValid, P.blendCompatible_compatible h₀ G hValid,
    P.blendCompatible_smooth h₀ G hValid hOpen ?_,?_⟩
  · intro i
    have he (a : A) (ha : a ∈ U i ∩ S) : G i a = i.elim J₀ (fun d ↦ g d a) := ite_eq_left ha
    have hB : SignedSourcePartition.SmoothSignedStructures
        (fun a ↦ i.elim J₀ (fun d ↦ g d a)) (U i ∩ S) := by
      cases i with
      | none => exact (J₀.toEndomorphism.contMDiff.comp contMDiff_snd).contMDiffOn
      | some d => exact hSmooth d
    exact hB.congr (fun p hp ↦ by rw [he p.1 hp.1])
  · intro a ha
    let d : ↥(S ∩ C) := ⟨a,ha⟩
    have hDF : g d a = F a := hAgree d a ⟨hPoint d,ha⟩
    apply P.blendCompatible_eq h₀ G hValid ha.1 (hDF ▸ hComp d a ⟨hPoint d,ha.1⟩)
    intro i hi
    rw [show G i a = i.elim J₀ (fun d ↦ g d a) from ite_eq_left ⟨hi,ha.1⟩]
    cases i with
    | none => exact ((show a ∉ C from hi) ha.2).elim
    | some e => exact hAgree e a ⟨hi,ha⟩

end JainFirst.NativeInterface.V2
