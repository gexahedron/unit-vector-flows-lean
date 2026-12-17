module

public import JainFirst.NativeInterface.V2.SignedSourcePartition
public import JainFirst.Floer.LocallyFiniteHamiltonianBlend

/-! Local signed coefficient extensions on a closed trace combine into
a smooth coefficient on the whole relative source region. -/

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {A B E H M ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {S : Set A} {U : ι → Set A}

namespace SignedSourcePartition

/-- The literal weighted combination with no target-dependent weights. -/
def blend (P : SignedSourcePartition S U) (F : ι → A → M → B) (a : A) (x : M) : B := by
  classical
  exact if ha : a ∈ (P.neighborhood : Set A) then
    Floer.locallyFiniteWeightedBlend P.weights
      (fun i (p : P.neighborhood) y ↦ F i p.val y) ⟨a,ha⟩ x
  else 0

theorem blend_eq (P : SignedSourcePartition S U) (F : ι → A → M → B)
    {a : A} (ha : a ∈ S) (x : M) {v : B}
    (h : ∀ i, a ∈ U i → F i a x = v) : P.blend F a x = v := by
  have hw := P.covers ha
  rw [blend, dite_eq_left hw]
  apply Floer.locallyFiniteWeightedBlend_eq _ _ (mem_univ (⟨a,hw⟩ : P.neighborhood)) x v
  intro i hi
  exact h i (P.subordinate i (subset_tsupport _ hi))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Restriction to an ambient open source neighborhood leaves the relative derivative unchanged. -/
theorem relativeSmoothWithinAt {V : Set A} (hV : IsOpen V) {q : A × M} (hq : q.1 ∈ V ∩ S)
    {K : Type*} [TopologicalSpace K] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    {f : A × M → N} (hf : ContMDiffOn ((𝓘(ℝ,A)).prod I) J ∞ f ((V ∩ S) ×ˢ univ)) :
    ContMDiffWithinAt ((𝓘(ℝ,A)).prod I) J ∞ f (S ×ˢ univ) q := by
  apply (hf q ⟨hq,mem_univ _⟩).mono_of_mem_nhdsWithin
  have vh : (Prod.fst ⁻¹' V : Set (A × M)) ∈ 𝓝 q :=
    (hV.preimage continuous_fst).mem_nhds hq.1
  exact Filter.mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds vh) self_mem_nhdsWithin)
    (fun _ h ↦ ⟨⟨h.1,h.2.1⟩,h.2.2⟩)

/-- Relative smoothness of the actual weighted coefficient on the whole signed source. -/
theorem blend_contMDiffOn (P : SignedSourcePartition S U) (F : ι → A → M → B)
    (hU : ∀ i, IsOpen (U i))
    (hF : ∀ i, ContMDiffOn ((𝓘(ℝ,A)).prod I) 𝓘(ℝ,B) ∞
      (fun p : A × M ↦ F i p.1 p.2) ((U i ∩ S) ×ˢ univ)) :
    ContMDiffOn ((𝓘(ℝ,A)).prod I) 𝓘(ℝ,B) ∞
      (fun p : A × M ↦ P.blend F p.1 p.2) (S ×ˢ univ) := by
  let U₀ : Set (P.neighborhood × M) := (Subtype.val ⁻¹' S) ×ˢ univ
  let incl (p : P.neighborhood × M) : A × M := (p.1.val,p.2)
  have hIncl : ContMDiff ((𝓘(ℝ,A)).prod I) ((𝓘(ℝ,A)).prod I) ∞ incl :=
    (contMDiff_subtype_val (U := P.neighborhood)).prodMap contMDiff_id
  let G (i : ι) (p : P.neighborhood) (y : M) := F i p.val y
  have hBlend : ContMDiffOn ((𝓘(ℝ,A)).prod I) 𝓘(ℝ,B) ∞
      (fun q : P.neighborhood × M ↦ Floer.locallyFiniteWeightedBlend P.weights G q.1 q.2) U₀ := by
    apply Floer.locallyFiniteWeightedBlend_contMDiffOn
    intro i q hq hi
    have hOn : ContMDiffWithinAt ((𝓘(ℝ,A)).prod I) 𝓘(ℝ,B) ∞
        (fun p : A × M ↦ F i p.1 p.2) (S ×ˢ univ) (incl q) :=
      relativeSmoothWithinAt (q := incl q) (hU i) ⟨P.subordinate i hi,hq.1⟩ (hF i)
    exact hOn.comp q (hIncl q).contMDiffWithinAt (fun _ hr ↦ hr)
  intro p hp
  let p₀ : P.neighborhood := ⟨p.1,P.covers hp.1⟩
  let L (q : A × M) : P.neighborhood × M := (lift P.neighborhood p₀ q.1,q.2)
  have hL : ContMDiffAt ((𝓘(ℝ,A)).prod I) ((𝓘(ℝ,A)).prod I) ∞ L p :=
    ((contMDiffAt_lift P.neighborhood p₀ p₀.property).comp p
      contMDiffAt_fst).prodMk contMDiffAt_snd
  have hMap : MapsTo L (S ×ˢ univ) U₀ := by
    intro q hq
    simpa only [L,U₀,mem_prod,mem_preimage,lift_of_mem _ _ (P.covers hq.1)] using hq
  refine ((hBlend _ (hMap hp)).comp p hL.contMDiffWithinAt hMap).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [comp_apply,blend,L,lift_of_mem _ _ (P.covers hq.1),dite_eq_left (P.covers hq.1),G]

/-- The additional member of an extension cover is the complement of the prescribed trace. -/
def closedTraceCover {X D : Type*} (C : Set X) (W : D → Set X) : Option D → Set X
  | none => Cᶜ
  | some d => W d

theorem closedTraceCover_isOpen {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsClosed C)
    {D : Type*} {W : D → Set X}
    (hW : ∀ d, IsOpen (W d)) (i : Option D) : IsOpen (closedTraceCover C W i) := by
  cases i with
  | none => exact hC.isOpen_compl
  | some d => exact hW d

theorem closedTraceCover_covers {X : Type*} {s C : Set X} {W : ↥(s ∩ C) → Set X}
    (hPoint : ∀ d : ↥(s ∩ C), d.val ∈ W d) : s ⊆ ⋃ i, closedTraceCover C W i := by
  intro p hp
  by_cases hc : p ∈ C
  · let d : ↥(s ∩ C) := ⟨p,hp,hc⟩
    exact mem_iUnion.2 ⟨some d,hPoint d⟩
  · exact mem_iUnion.2 ⟨none,hc⟩

end SignedSourcePartition

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Extend a linear coefficient from its closed parameter trace to the
entire signed source while retaining its prescribed value at all trace points. -/
theorem exists_smoothSignedCoefficient [FiniteDimensional ℝ A] {C : Set A}
    (hC : IsClosed C) (F : A → M → B)
    (hLocal : ∀ p ∈ S ∩ C, ∃ (W : Set A) (g : A → M → B),
      IsOpen W ∧ p ∈ W ∧
      ContMDiffOn ((𝓘(ℝ,A)).prod I) 𝓘(ℝ,B) ∞ (fun q : A × M ↦ g q.1 q.2)
        ((W ∩ S) ×ˢ univ) ∧ ∀ a ∈ W ∩ (S ∩ C), ∀ x, g a x = F a x) :
    ∃ g : A → M → B,
      ContMDiffOn ((𝓘(ℝ,A)).prod I) 𝓘(ℝ,B) ∞ (fun q : A × M ↦ g q.1 q.2) (S ×ˢ univ) ∧
        ∀ a ∈ S ∩ C, ∀ x, g a x = F a x := by
  classical
  choose W g hW hPoint hSmooth hAgree using fun p : ↥(S ∩ C) ↦ hLocal p.val p.property
  let U := SignedSourcePartition.closedTraceCover C W
  let G (i : Option ↥(S ∩ C)) : A → M → B := i.elim (fun _ _ ↦ 0) g
  have hOpen : ∀ i, IsOpen (U i) := SignedSourcePartition.closedTraceCover_isOpen hC hW
  obtain ⟨P⟩ := SignedSourcePartition.exists_subordinate S U hOpen
    (SignedSourcePartition.closedTraceCover_covers hPoint)
  refine ⟨P.blend G, P.blend_contMDiffOn G hOpen ?_, ?_⟩
  · intro i
    cases i with
    | none => exact contMDiffOn_const
    | some d => exact hSmooth d
  · intro a ha x
    apply P.blend_eq G ha.1 x
    intro i hi
    cases i with
    | none => exact (hi ha.2).elim
    | some d => exact hAgree d a ⟨hi,ha⟩ x

end JainFirst.NativeInterface.V2
