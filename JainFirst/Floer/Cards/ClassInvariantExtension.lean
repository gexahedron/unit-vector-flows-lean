module

public import JainFirst.Floer.Cards.BookkeepingClassInvariant

/-!
# Changes of source on the expanded punctured discs

A marked disc automorphism gives an actual homeomorphism of the punctured sources, hence of
their embedded ranges. If this change of source extends continuously to the compactified disc,
the extended solution maps agree by density. The existence of the continuous extension and the
chain comparison are not assumed implicitly or asserted by this file.
-/

public noncomputable section

open Function Set Metric TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

namespace DiscAutomorphism

variable {n : ℕ} {d e : PolygonDomain n}

/-- The inverse of a marked reparametrization matches the same labelled punctures. -/
theorem inv_puncture (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (n + 1)) :
    f.invFun (e.puncture i) = d.puncture i := by
  rw [← hf i]
  exact f.inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary i))

/-- A marked disc automorphism restricts to a homeomorphism of the punctured sources. -/
def surfaceHomeomorph (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) : d.surface ≃ₜ e.surface where
  toFun z := ⟨f.toFun z, d.mapsTo_surface_of_punctures f hf z.property⟩
  invFun z := ⟨f.invFun z,
    e.mapsTo_surface_of_punctures f.symm (f.inv_puncture hf) z.property⟩
  left_inv z := Subtype.ext (f.inverse.1 z.property.1)
  right_inv z := Subtype.ext (f.inverse.2 z.property.1)
  continuous_toFun := (f.continuous.comp_continuous continuous_subtype_val
    (fun z ↦ z.property.1)).subtype_mk _
  continuous_invFun := (f.continuous_inv.comp_continuous continuous_subtype_val
    (fun z ↦ z.property.1)).subtype_mk _

end DiscAutomorphism

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}
  {D : PolygonData d form} {D' : PolygonData e form}

/-- The change of expanded source before adding the end intervals. -/
def PolygonExpansion.rangeReparametrization (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    range P.embed ≃ₜ range Q.embed :=
  (P.isEmbedding.toHomeomorph.symm.trans (f.surfaceHomeomorph hf)).trans
    Q.isEmbedding.toHomeomorph

/-- Continuous extensions in both directions of a homeomorphism of the punctured sources
are automatically inverse on the compactified discs. Existence of the two extensions is an
explicit hypothesis. -/
def PolygonExpansion.homeomorphOfExtensions (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (F : d.surface ≃ₜ e.surface) (φ ψ : C(closedDisc, closedDisc))
    (hφ : ∀ z, φ (P.embed z) = Q.embed (F z))
    (hψ : ∀ z, ψ (Q.embed z) = P.embed (F.symm z)) : closedDisc ≃ₜ closedDisc where
  toFun := φ
  invFun := ψ
  left_inv := by
    have h : (fun z ↦ ψ (φ z)) = id := Continuous.ext_on P.dense_range_embed
      (ψ.continuous.comp φ.continuous) continuous_id (by
        rintro _ ⟨z, rfl⟩
        change ψ (φ (P.embed z)) = P.embed z
        rw [hφ, hψ, F.symm_apply_apply])
    exact fun z ↦ congrFun h z
  right_inv := by
    have h : (fun z ↦ φ (ψ z)) = id := Continuous.ext_on Q.dense_range_embed
      (φ.continuous.comp ψ.continuous) continuous_id (by
        rintro _ ⟨z, rfl⟩
        change φ (ψ (Q.embed z)) = Q.embed z
        rw [hψ, hφ, F.apply_symm_apply])
    exact fun z ↦ congrFun h z
  continuous_toFun := φ.continuous
  continuous_invFun := ψ.continuous

/-- Any continuous extension of the change of expanded source identifies the filled maps.
This is conditional on the explicit extension equation `hφ`; it does not claim that such an
extension has been constructed. -/
theorem FilledPolygon.map_eq_comp_of_reparametrization
    {P : PolygonExpansion D} {Q : PolygonExpansion D'}
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}
    (u : FilledPolygon P L chord) (v : FilledPolygon Q L chord)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (huv : EqOn u.solution.toFun (v.solution.toFun ∘ f.toFun) d.surface)
    (φ : C(closedDisc, closedDisc))
    (hφ : ∀ z : d.surface, φ (P.embed z) = Q.embed (f.surfaceHomeomorph hf z)) :
    u.map = v.map.comp φ := by
  have heq : EqOn u.map (v.map.comp φ) (range P.embed) := by
    rintro _ ⟨z, rfl⟩
    rw [u.map_eq, ContinuousMap.comp_apply, hφ, v.map_eq]
    exact huv z.property
  ext z
  exact congrFun (Continuous.ext_on P.dense_range_embed u.map.continuous
    (v.map.comp φ).continuous heq) z

end JainFirst.Floer
