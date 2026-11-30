module

public import JainFirst.NativeInterface.V2.QuadrilateralPatchGeometry
public import JainFirst.NativeInterface.V2.QuadrilateralChartCorners
import all JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch

/-! The actual four-marked patch collection satisfies the overlap clauses
at positive parameters and finite corners. -/

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

/-- The actual chart collection supported on quadrilateral parents. -/
def quadrilateralAtlas {O : Type} (q b n m : ℕ) : Set (SewingPatch O q b n m) :=
  {C | ∃ h : n = 3, QuadrilateralPatch (h ▸ C)}

private theorem endpointSource {s : Fin 2} {p : SewingParameters 1 0} (hp : SewingPositive p) :
    p ∈ (quadrilateralEndpointChart s).source := by
  rwa [quadrilateralEndpointChart_source]

private theorem interiorSource {p : SewingParameters 0 1} (hp : SewingPositive p) :
    p ∈ (normalizedInteriorChart 1).source := by
  rwa [normalizedInteriorChart_source]

private theorem endpoint_parameter_eq {s s' : Fin 2} {p p' : SewingParameters 1 0}
    (hp : SewingPositive p) (hp' : SewingPositive p')
    (h : quadrilateralEndpointChart s p = quadrilateralEndpointChart s' p') : p = p' := by
  by_cases he : s = s'
  · subst s'
    exact (quadrilateralEndpointChart s).injOn (endpointSource hp) (endpointSource hp') h
  · have ha := (quadrilateralEndpointChart s).map_source (endpointSource hp)
    have hb := (quadrilateralEndpointChart s').map_source (endpointSource hp')
    rw [h] at ha
    fin_cases s <;> fin_cases s'
    · exact (he rfl).elim
    · exact (Set.disjoint_left.mp firstSecondSewingChart_targets_disjoint ha hb).elim
    · exact (Set.disjoint_left.mp firstSecondSewingChart_targets_disjoint hb ha).elim
    · exact (he rfl).elim

private theorem same_parameter_eq {O : Type} {q b m m'}
    {C : SewingPatch O q b 3 m} {C' : SewingPatch O q b 3 m'}
    (hC : QuadrilateralPatch C) (hC' : QuadrilateralPatch C')
    {p p' : SewingParameters q b} (hp : SewingPositive p) (hp' : SewingPositive p')
    (h : C.parentDomain p = C'.parentDomain p') : p = p' := by
  cases hC with
  | interior X d =>
    cases hC' with
    | interior Y e =>
      exact (normalizedInteriorChart 1).injOn (interiorSource hp) (interiorSource hp') (Subtype.ext h)
  | boundary s X v d =>
    cases hC' with
    | boundary s' Y w e =>
      have hP := (quadrilateralBoundarySewingPatch_parent s X v d p).symm.trans
        (h.trans (quadrilateralBoundarySewingPatch_parent s' Y w e p'))
      exact endpoint_parameter_eq hp hp' (Subtype.ext hP)

/-- All same-dimensional actual coordinate overlaps on quadrilateral parents
are the identity in the parameter, with the relative disc gauge on the surface. -/
theorem quadrilateralAtlas_plumbingOverlap {O : Type} :
    PlumbingOverlapRealization (@quadrilateralAtlas O) (fun _ _ _ _ _ _ ↦ id) := by
  intro q b n m C C' hC hC'
  obtain ⟨rfl, hC⟩ := hC
  obtain ⟨he, hC'⟩ := hC'
  cases he
  intro p p' hp hp' h
  exact ⟨same_parameter_eq hC hC' hp hp' h, quadrilateralPatch_overlap_embedding hC hC' hp hp'⟩

private def nonnegativeParameters (q b : ℕ) : Set (SewingParameters q b) :=
  {p | ∀ i, 0 ≤ p.1 i}

private def cornerNeighborhood {q b q' b' : ℕ}
    (θ : SewingParameters q b → SewingParameters q' b')
    (ψ : SewingParameters q' b' → SewingParameters q b)
    (p : SewingParameters q b) (p' : SewingParameters q' b') : Prop :=
  ∃ (U : Set (SewingParameters q b)) (V : Set (SewingParameters q' b')),
    p ∈ U ∧ p' ∈ V ∧ U ⊆ nonnegativeParameters q b ∧ V ⊆ nonnegativeParameters q' b' ∧
    IsOpen {x : nonnegativeParameters q b | x.val ∈ U} ∧
    IsOpen {x : nonnegativeParameters q' b' | x.val ∈ V} ∧
    ContDiffOn ℝ ∞ θ U ∧ ContDiffOn ℝ ∞ ψ V ∧ θ p = p' ∧
    ∃ e : U ≃ₜ V, (∀ x, (e x).val = θ x.val) ∧ (∀ x, (e.symm x).val = ψ x.val)

private theorem cornerNeighborhood_id {q b} {p p' : SewingParameters q b}
    (hp : p ∈ nonnegativeParameters q b) (he : p = p') :
    cornerNeighborhood id id p p' := by
  subst p'
  let C := nonnegativeParameters q b
  have hU : {x : C | x.val ∈ C} = univ := by simp
  refine ⟨C, C, hp, hp, Subset.rfl, Subset.rfl, ?_, ?_,
    contDiff_id.contDiffOn, contDiff_id.contDiffOn, rfl, Homeomorph.refl C, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [hU]
    exact isOpen_univ
  · rw [hU]
    exact isOpen_univ

private theorem same_corner_limit {O : Type} {q b m m'}
    {C : SewingPatch O q b 3 m} {C' : SewingPatch O q b 3 m'}
    (hC : QuadrilateralPatch C) (hC' : QuadrilateralPatch C')
    {p p' : SewingParameters q b} (sewingSeq sewingSeq' : ℕ → SewingParameters q b)
    (he : ∀ k, SewingPositive (sewingSeq k) ∧ SewingPositive (sewingSeq' k) ∧
      C.parentDomain (sewingSeq k) = C'.parentDomain (sewingSeq' k))
    (ht : Tendsto sewingSeq atTop (𝓝 p)) (ht' : Tendsto sewingSeq' atTop (𝓝 p')) : p = p' :=
  tendsto_nhds_unique ht (ht'.congr fun k ↦ (same_parameter_eq hC hC'
    (he k).1 (he k).2.1 (he k).2.2).symm)

private theorem mixed_positive {O : Type} (s : Fin 2) (X Y : Fin 4 → O) (v : Fin 2)
    (d : Domain 2) (e : Domain 3) (p : SewingParameters 1 0) (u : SewingParameters 0 1)
    (hp : SewingPositive p)
    (he : (quadrilateralBoundarySewingPatch s X v d).parentDomain p =
      (normalizedRepresentativeSewingPatch Y Y e ∅).parentDomain u) :
    quadrilateralInteriorTransition s p = u ∧ (quadrilateralInteriorTransition s).symm u = p := by
  rw [quadrilateralBoundarySewingPatch_parent] at he
  exact quadrilateralInteriorTransition_apply_of_equal s hp (Subtype.ext he)

private theorem mixed_corner {O : Type} (s : Fin 2) (X Y : Fin 4 → O) (v : Fin 2)
    (d : Domain 2) (e : Domain 3) {p : SewingParameters 1 0} {u : SewingParameters 0 1}
    (hp : p ∈ nonnegativeParameters 1 0)
    (sewingSeq : ℕ → SewingParameters 1 0) (sewingSeq' : ℕ → SewingParameters 0 1)
    (he : ∀ k, SewingPositive (sewingSeq k) ∧
      (quadrilateralBoundarySewingPatch s X v d).parentDomain (sewingSeq k) =
      (normalizedRepresentativeSewingPatch Y Y e ∅).parentDomain (sewingSeq' k))
    (ht : Tendsto sewingSeq atTop (𝓝 p)) (ht' : Tendsto sewingSeq' atTop (𝓝 u)) :
    cornerNeighborhood (quadrilateralInteriorTransition s) (quadrilateralInteriorTransition s).symm p u ∧
      cornerNeighborhood (quadrilateralInteriorTransition s).symm (quadrilateralInteriorTransition s) u p := by
  have h (k : ℕ) : SewingPositive (sewingSeq k) ∧
        quadrilateralEndpointChart s (sewingSeq k) = normalizedInteriorChart 1 (sewingSeq' k) := by
    refine ⟨(he k).1, Subtype.ext ?_⟩
    exact (quadrilateralBoundarySewingPatch_parent s X v d (sewingSeq k)).symm.trans (he k).2
  obtain ⟨hs, _, hx⟩ := quadrilateralInteriorTransition_at_finite_limits s hp sewingSeq sewingSeq' h ht ht'
  obtain ⟨U, V, hpU, huV, hgU, hgV, hoU, hoV, hdU, hdV, he', f, hF, hF'⟩ :=
    quadrilateralInteriorTransition_corner s hp sewingSeq sewingSeq' h ht ht'
  refine ⟨⟨U, V, hpU, huV, hgU, hgV, hoU, hoV, hdU, hdV, he', f, hF, hF'⟩,
    ⟨V, U, huV, hpU, hgV, hgU, hoV, hoU, hdV, hdU, ?_, f.symm, hF', hF⟩⟩
  rw [← hx]
  exact (quadrilateralInteriorTransition s).left_inv hs

/-- The four-marked collection satisfies the full finite-corner overlap
interface, including comparisons with a different number of gluing coordinates. -/
theorem quadrilateralAtlas_cornerOverlap {O : Type} :
    CornerOverlapRealization (@quadrilateralAtlas O) (fun _ _ _ _ _ _ ↦ id) := by
  refine ⟨?_, ?_⟩
  · intro q b n m C C' hC hC' _
    obtain ⟨rfl, hC⟩ := hC
    obtain ⟨he, hC'⟩ := hC'
    cases he
    intro p p' hp _ ⟨sewingSeq, sewingSeq', hSeq, ht, ht'⟩
    have h := same_corner_limit hC hC' sewingSeq sewingSeq' hSeq ht ht'
    obtain ⟨U, V, hpU, hpV, hgU, hgV, hoU, hoV, hdU, hdV, he', hF⟩ := cornerNeighborhood_id hp h
    exact ⟨he', U, V, hpU, hpV, hgU, hgV, hoU, hoV, hdU, hdV, hF⟩
  · intro q b q' b' n m m' C C' hC hC' _
    obtain ⟨rfl, hC⟩ := hC
    obtain ⟨he, hC'⟩ := hC'
    cases he
    cases hC with
    | interior X d =>
      cases hC' with
      | interior Y e =>
        refine ⟨id, id, fun _ _ hp hp' h ↦ ?_, fun _ _ hp _ ⟨sewingSeq, sewingSeq', he', ht, ht'⟩ ↦ ?_⟩
        · have hP := same_parameter_eq (.interior X d) (.interior Y e) hp hp' h
          exact ⟨hP, hP.symm⟩
        · exact cornerNeighborhood_id hp (same_corner_limit (.interior X d) (.interior Y e) sewingSeq sewingSeq' he' ht ht')
      | boundary s Y v e =>
        let E := quadrilateralInteriorTransition s
        refine ⟨E.symm, E, fun p p' _ hp' h ↦ ?_, fun _ _ _ hp' ⟨sewingSeq, sewingSeq', hSeq, ht, ht'⟩ ↦ ?_⟩
        · exact (mixed_positive s Y X v e d p' p hp' h.symm).symm
        · exact (mixed_corner s Y X v e d hp' sewingSeq' sewingSeq
            (fun k ↦ ⟨(hSeq k).2.1, (hSeq k).2.2.symm⟩) ht' ht).2
    | boundary s X v d =>
      cases hC' with
      | interior Y e =>
        let E := quadrilateralInteriorTransition s
        refine ⟨E, E.symm, fun p p' hp _ h ↦ ?_, fun _ _ hp _ ⟨sewingSeq, sewingSeq', hSeq, ht, ht'⟩ ↦ ?_⟩
        · exact mixed_positive s X Y v d e p p' hp h
        · exact (mixed_corner s X Y v d e hp sewingSeq sewingSeq'
            (fun k ↦ ⟨(hSeq k).1, (hSeq k).2.2⟩) ht ht').1
      | boundary s' Y v' e =>
        refine ⟨id, id, fun _ _ hp hp' h ↦ ?_, fun _ _ hp _ ⟨sewingSeq, sewingSeq', hSeq, ht, ht'⟩ ↦ ?_⟩
        · have hP := same_parameter_eq (.boundary s X v d) (.boundary s' Y v' e) hp hp' h
          exact ⟨hP, hP.symm⟩
        · exact cornerNeighborhood_id hp
            (same_corner_limit (.boundary s X v d) (.boundary s' Y v' e) sewingSeq sewingSeq' hSeq ht ht')

end JainFirst.NativeInterface.V2
