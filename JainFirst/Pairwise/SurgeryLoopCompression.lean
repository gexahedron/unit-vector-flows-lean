module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
public import Mathlib.Tactic

@[expose] public section

/-!
# The topological interface for the edge-surgery cobordism

The path-pushing theorem is already proved in the pinned Tau Ceti library.
We specialize its family to one simply connected open set, and attach an
actual deformation of the remaining piece onto its end. No general van
Kampen theorem, fundamental-group presentation, or new handle homology is
needed by these endpoints.
-/

noncomputable section

open Set
open scoped unitInterval

namespace JainFirst.Pairwise.SurgeryTopology

variable {X : Type*} [TopologicalSpace X]

/-- Specialize Tau Ceti's actual path-pushing theorem to two open sets. -/
theorem homotopic_into_left_of_open_cover
    {U V : Set X} (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V))
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (p : Path x y) :
    ∃ q : Path x y, Set.range q ⊆ U ∧ p.Homotopic q := by
  apply Path.exists_range_subset_homotopic (V := U) (W := fun _ : Unit => V)
    (fun z => ?_) (fun _ => hV) (fun _ => ?_) (by simp [Pairwise]) hx hy p
  · rcases hcover z with hz | hz
    · exact Or.inl (hUopen.mem_nhds hz)
    · exact Or.inr ⟨(), hVopen.mem_nhds hz⟩
  · simpa only [inter_comm] using hUV

/-- The left open set is full on actual fundamental-groupoid arrows. -/
theorem inclusion_pathClass_surjective
    {U V : Set X} (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V)) (x y : U) :
    Function.Surjective (fun p : Path.Homotopic.Quotient x y =>
      p.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))) := by
  intro p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨q, hq, hpq⟩ :=
      homotopic_into_left_of_open_cover hUopen hVopen hcover hV hUV x.2 y.2 p
    let q' : Path x y := q.codRestrict fun t => hq ⟨t, rfl⟩
    refine ⟨Path.Homotopic.Quotient.mk q', ?_⟩
    change Path.Homotopic.Quotient.mk (q'.map continuous_subtype_val) = _
    rw [show q'.map continuous_subtype_val = q from Path.map_codRestrict _ _]
    exact Path.Homotopic.Quotient.eq.mpr hpq.symm

/-- Inclusion of the left open set is surjective on Mathlib's fundamental groups. -/
theorem inclusion_fundamentalGroup_surjective
    {U V : Set X} (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V)) (x : U) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) x) := by
  intro p
  obtain ⟨q, hq⟩ :=
    inclusion_pathClass_surjective hUopen hVopen hcover hV hUV x x p.toPath
  refine ⟨FundamentalGroup.fromPath q, ?_⟩
  ext : 1
  exact hq

/-- An actual relative deformation carries paths into its target subset.
The endpoints remain fixed throughout the homotopy. -/
theorem homotopic_into_of_deformation
    {A : Set X} (r : C(X, X)) (hr : Set.range r ⊆ A)
    (H : (ContinuousMap.id X).HomotopyRel r A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (p : Path x y) :
    ∃ q : Path x y, Set.range q ⊆ A ∧ p.Homotopic q := by
  let q := (p.map r.continuous).cast (H.fst_eq_snd hx) (H.fst_eq_snd hy)
  refine ⟨q, ?_, ?_⟩
  · rintro z ⟨t, rfl⟩
    exact hr ⟨p t, rfl⟩
  · refine ⟨{
      toFun := fun st => H (st.1, p st.2)
      continuous_toFun := by fun_prop
      map_zero_left := by intro t; exact H.apply_zero (p t)
      map_one_left := by intro t; exact H.apply_one (p t)
      prop' := ?_ }⟩
    intro s t ht
    rcases ht with ht | ht
    · subst t
      change H (s, p 0) = p 0
      rw [p.source]
      exact H.eq_fst s hx
    · obtain rfl := ht
      change H (s, p 1) = p 1
      rw [p.target]
      exact H.eq_fst s hy

/-- Attach the actual collar deformation of `U` onto the chosen end `T`.
Every path in the full cobordism with endpoints in `T` then moves into `T`.
All inputs are topological maps, relative homotopies and open-cover facts. -/
theorem homotopic_into_end_of_open_cover
    {U V T : Set X} (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V))
    (hTU : T ⊆ U) (r : C(U, U))
    (hr : ∀ z, (r z : X) ∈ T)
    (H : (ContinuousMap.id U).HomotopyRel r (Subtype.val ⁻¹' T))
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) (p : Path x y) :
    ∃ q : Path x y, Set.range q ⊆ T ∧ p.Homotopic q := by
  obtain ⟨p', hp', hpp'⟩ :=
    homotopic_into_left_of_open_cover hUopen hVopen hcover hV hUV (hTU hx) (hTU hy) p
  let pU : Path (⟨x, hTU hx⟩ : U) ⟨y, hTU hy⟩ :=
    p'.codRestrict fun t => hp' ⟨t, rfl⟩
  have hr' : Set.range r ⊆ Subtype.val ⁻¹' T := by
    rintro z ⟨z', rfl⟩
    exact hr z'
  obtain ⟨qU, hqU, hpUqU⟩ := homotopic_into_of_deformation r hr' H hx hy pU
  refine ⟨qU.map continuous_subtype_val, ?_, hpp'.trans ?_⟩
  · rintro z ⟨t, rfl⟩
    exact hqU ⟨t, rfl⟩
  · have h := hpUqU.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
    rwa [show pU.map continuous_subtype_val = p' from Path.map_codRestrict _ _] at h

/-- The precise loop-surjection conclusion used to transfer torus monotonicity
and even Maslov index to the surgery cobordism. -/
theorem end_fundamentalGroup_surjective
    {U V T : Set X} (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V))
    (hTU : T ⊆ U) (r : C(U, U)) (hr : ∀ z, (r z : X) ∈ T)
    (H : (ContinuousMap.id U).HomotopyRel r (Subtype.val ⁻¹' T)) (x : T) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)) x) := by
  intro p
  obtain ⟨p', hp'⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  obtain ⟨q, hq, hpq⟩ := homotopic_into_end_of_open_cover
    hUopen hVopen hcover hV hUV hTU r hr H x.2 x.2 p'
  let qT : Path x x := q.codRestrict fun t => hq ⟨t, rfl⟩
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk qT), ?_⟩
  ext : 1
  change Path.Homotopic.Quotient.mk (qT.map continuous_subtype_val) = _
  rw [show qT.map continuous_subtype_val = q from Path.map_codRestrict _ _]
  exact (Path.Homotopic.Quotient.eq.mpr hpq.symm).trans hp'

end JainFirst.Pairwise.SurgeryTopology
