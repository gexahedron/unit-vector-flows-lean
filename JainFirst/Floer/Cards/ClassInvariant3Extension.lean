module

public import JainFirst.Floer.Cards.ClassInvariant3Cover
public import JainFirst.Floer.Cards.ClassInvariant3EndLimit
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.Cards.ClassInvariantExtension
import all JainFirst.Floer.Disc
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Continuous compactified extensions of marked changes of source

A compact core and finitely many square collars give a compact quotient presentation of
the expanded disc. The actual reparametrized maps on these pieces agree on every fibre,
so they descend continuously. Their limiting edges have the same normalized parameter.
Applying the construction to the inverse gives a homeomorphism.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.PolygonExpansion

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}
  {D : PolygonData d form} {D' : PolygonData e form}

/-- Every actual marked change of source extends continuously to the expanded discs,
affinely with the same normalized parameter on each added interval. -/
theorem exists_affine_extension (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∃ φ : C(closedDisc, closedDisc),
      (∀ z : d.surface, φ (P.embed z) = Q.embed (f.surfaceHomeomorph hf z)) ∧
      (∀ i t, φ (P.endBoundary i t) = Q.endBoundary i t) := by
  classical
  obtain ⟨K, hK, hKS, hcover⟩ := D.exists_compact_core
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let v : C(K, d.surface) :=
    ⟨fun z ↦ ⟨z, hKS z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let A := K ⊕ (Σ _i : Fin (n + 1), ChordInterval × ChordInterval)
  let src : C(A, closedDisc) :=
    ⟨Sum.elim (fun z ↦ P.embed (v z)) (fun q ↦ P.endCollar q.1 q.2),
      continuous_sum_dom.mpr ⟨P.embed.continuous.comp v.continuous,
        (ContinuousMap.sigma (fun i ↦ P.endCollar i)).continuous⟩⟩
  let dst : C(A, closedDisc) :=
    ⟨Sum.elim (fun z ↦ Q.embed (f.surfaceHomeomorph hf (v z)))
        (fun q ↦ P.reparametrizedEndCollar Q f hf q.1 q.2),
      continuous_sum_dom.mpr
        ⟨Q.embed.continuous.comp ((f.surfaceHomeomorph hf).continuous.comp v.continuous),
          (ContinuousMap.sigma (fun i ↦ P.reparametrizedEndCollar Q f hf i)).continuous⟩⟩
  have hpieces (x : A) :
      (∃ z : d.surface, src x = P.embed z ∧ dst x = Q.embed (f.surfaceHomeomorph hf z)) ∨
      (∃ i t, src x = P.endBoundary i t ∧ dst x = Q.endBoundary i t) := by
    rcases x with x | ⟨i, x, t⟩
    · exact Or.inl ⟨v x, rfl, rfl⟩
    · by_cases hx : x = 0
      · subst x
        exact Or.inr ⟨i, t, P.endCollar_zero i t,
          P.reparametrizedEndCollar_zero Q f hf i t⟩
      · exact Or.inl ⟨_, P.endCollar_of_ne i hx t,
          P.reparametrizedEndCollar_of_ne Q f hf i hx t⟩
  have hsub : range P.embed ⊆ range src := by
    rintro _ ⟨z, rfl⟩
    rcases hcover z with hz | ⟨i, w, hw, heq⟩
    · exact ⟨Sum.inl ⟨z, hz⟩, congrArg P.embed (Subtype.ext rfl)⟩
    · have hm := P.mem_range_endCollar_of_mem_endHalfStrip i hw
      have hz : (⟨(D.endChart i).toFun w,
          (D.endChart i).mapsTo_surface hw⟩ : d.surface) = z := Subtype.ext heq
      rw [hz] at hm
      obtain ⟨p, hp⟩ := hm
      exact ⟨Sum.inr ⟨i, p⟩, hp⟩
  have hsurj : Surjective src := by
    intro y
    have hy := (P.dense_range_embed.mono hsub) y
    rwa [(isCompact_range src.continuous).isClosed.closure_eq] at hy
  have hfibres : FactorsThrough dst src := by
    intro x y heq
    rcases hpieces x with ⟨z, hx, hx'⟩ | ⟨i, t, hx, hx'⟩ <;>
      rcases hpieces y with ⟨w, hy, hy'⟩ | ⟨j, u, hy, hy'⟩
    · rw [hx, hy] at heq
      rw [hx', hy', P.isEmbedding.injective heq]
    · rw [hx, hy] at heq
      exact (P.endBoundary_not_mem_range j u ⟨z, heq⟩).elim
    · rw [hx, hy] at heq
      exact (P.endBoundary_not_mem_range i t ⟨w, heq.symm⟩).elim
    · rw [hx, hy] at heq
      have hp := P.endBoundary_injective (a₁ := (i, t)) (a₂ := (j, u)) heq
      rw [hx', hy']
      exact congrArg (fun p : Fin (n + 1) × ChordInterval ↦ Q.endBoundary p.1 p.2) hp
  have hquot : IsQuotientMap src :=
    IsQuotientMap.of_surjective_continuous hsurj src.continuous
  let φ : C(closedDisc, closedDisc) := hquot.lift dst hfibres
  have hφ (x : A) : φ (src x) = dst x :=
    congrArg (fun m : C(A, closedDisc) ↦ m x) (hquot.lift_comp dst hfibres)
  refine ⟨φ, ?_, ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := hsub (mem_range_self z)
    rw [← hx, hφ]
    rcases hpieces x with ⟨w, hw, hw'⟩ | ⟨i, t, hw, _⟩
    · have hz : w = z := P.isEmbedding.injective (hw.symm.trans hx)
      simpa only [hz] using hw'
    · exact (P.endBoundary_not_mem_range i t ⟨z, hx.symm.trans hw⟩).elim
  · intro i t
    have hs : src (Sum.inr ⟨i, (0, t)⟩) = P.endBoundary i t := P.endCollar_zero i t
    rw [← hs, hφ]
    exact P.reparametrizedEndCollar_zero Q f hf i t

/-- The actual compactified marked change of source is a homeomorphism, and each added
interval is mapped affinely with the same normalized parameter. -/
theorem exists_affine_homeomorph (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∃ φ : closedDisc ≃ₜ closedDisc,
      (∀ z : d.surface, φ (P.embed z) = Q.embed (f.surfaceHomeomorph hf z)) ∧
      (∀ i t, φ (P.endBoundary i t) = Q.endBoundary i t) := by
  obtain ⟨φ, hφ, he⟩ := P.exists_affine_extension Q f hf
  obtain ⟨ψ, hψ, _⟩ := Q.exists_affine_extension P f.symm (f.inv_puncture hf)
  let F := f.surfaceHomeomorph hf
  have hψ' : ∀ z : e.surface, ψ (Q.embed z) = P.embed (F.symm z) := by
    intro z
    rw [hψ]
    congr 1
  exact ⟨P.homeomorphOfExtensions Q F φ ψ hφ hψ', hφ, he⟩

end JainFirst.Floer.PolygonExpansion
