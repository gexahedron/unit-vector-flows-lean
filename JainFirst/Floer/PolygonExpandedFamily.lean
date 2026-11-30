module

public import JainFirst.Floer.Cards.ClassInvariant3Cover
public import JainFirst.Floer.Cards.ClassInvariantExtension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! Parametric extension on the actual expanded polygon, by its compact core
and closed square collars. -/

public noncomputable section

open Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.PolygonExpansion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}

local notation "Square" => (ChordInterval × ChordInterval)

/-- Continuity on one compact core and on the genuine closed collars
gives joint continuity on the chosen expanded disc. -/
theorem exists_parameterExtension {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    (P : PolygonExpansion D) (f : A × d.surface → Y) (hf : Continuous f)
    (ell : Fin (n + 1) → A × ChordInterval → Y)
    (c : Fin (n + 1) → A × Square → Y) (hc : ∀ i, Continuous (c i))
    (hEnd : ∀ a i t, c i (a, (0, t)) = ell i (a, t))
    (hRef : ∀ a i (s : ChordInterval) (_hs : s ≠ 0) t,
      c i (a, (s,t)) = f (a, ⟨(D.endChart i).positivePoint (-Real.log (s : ℝ)) t,
        (D.endChart i).positivePoint_mem_surface
          (neg_nonneg.mpr (Real.log_nonpos s.property.1 s.property.2)) t⟩)) :
    ∃ F : C(A × closedDisc, Y),
      (∀ a z, F (a, P.embed z) = f (a, z)) ∧ ∀ a i t, F (a, P.endBoundary i t) = ell i (a, t) := by
  classical
  obtain ⟨K, hK, hKS, hcover⟩ := D.exists_compact_core
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let v : C(K, d.surface) := ⟨fun z ↦ ⟨z, hKS z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let Ends := Σ _i : Fin (n + 1), Square
  let Pieces := K ⊕ Ends
  let src : C(Pieces, closedDisc) := ⟨Sum.elim (P.embed ∘ v) (fun q ↦ P.endCollar q.1 q.2),
    continuous_sum_dom.mpr ⟨P.embed.continuous.comp v.continuous,
      (ContinuousMap.sigma (fun i ↦ P.endCollar i)).continuous⟩⟩
  let dst (a : A × Pieces) : Y := Sum.elim (fun z ↦ f (a.1, v z))
    (fun q : Ends ↦ c q.1 (a.1, q.2)) a.2
  have hDst : Continuous dst := by
    let g : A × Pieces ≃ₜ (A × K) ⊕ (A × Ends) := Homeomorph.prodSumDistrib
    let h : A × Ends ≃ₜ (Σ _i : Fin (n + 1), Square × A) :=
      (Homeomorph.prodComm A Ends).trans Homeomorph.sigmaProdDistrib
    let c' (i : Fin (n + 1)) : C(Square × A, Y) :=
      ⟨fun p ↦ c i (p.2, p.1), (hc i).comp continuous_swap⟩
    have hLeft : Continuous (fun p : A × K ↦ f (p.1, v p.2)) :=
      hf.comp (continuous_fst.prodMk (v.continuous.comp continuous_snd))
    have hRight : Continuous (fun p : A × Ends ↦ c p.2.1 (p.1, p.2.2)) :=
      (ContinuousMap.sigma c').continuous.comp h.continuous
    have hSum : Continuous (Sum.elim (fun p : A × K ↦ f (p.1, v p.2))
        (fun p : A × Ends ↦ c p.2.1 (p.1, p.2.2))) :=
      continuous_sum_dom.mpr ⟨hLeft,hRight⟩
    have h := hSum.comp g.continuous
    apply h.congr
    rintro ⟨a, z | q⟩ <;> rfl
  have hPieces (a : A) (x : Pieces) :
      (∃ z : d.surface, src x = P.embed z ∧ dst (a,x) = f (a,z)) ∨
      (∃ i t, src x = P.endBoundary i t ∧ dst (a,x) = ell i (a,t)) := by
    rcases x with x | ⟨i, s, t⟩
    · exact Or.inl ⟨v x, rfl, rfl⟩
    · by_cases hs : s = 0
      · subst s
        exact Or.inr ⟨i,t,P.endCollar_zero i t,hEnd a i t⟩
      · exact Or.inl ⟨_,P.endCollar_of_ne i hs t,hRef a i s hs t⟩
  have hSub : range P.embed ⊆ range src := by
    rintro _ ⟨z, rfl⟩
    rcases hcover z with hz | ⟨i, w, hw, heq⟩
    · exact ⟨Sum.inl ⟨z, hz⟩, congrArg P.embed (Subtype.ext rfl)⟩
    · have hq := P.mem_range_endCollar_of_mem_endHalfStrip i hw
      have hz : (⟨(D.endChart i).toFun w,(D.endChart i).mapsTo_surface hw⟩ : d.surface) = z :=
        Subtype.ext heq
      rw [hz] at hq
      obtain ⟨p, hp⟩ := hq
      exact ⟨Sum.inr ⟨i,p⟩,hp⟩
  have hSurj : Surjective src := by
    intro y
    have hy := (P.dense_range_embed.mono hSub) y
    rwa [(isCompact_range src.continuous).isClosed.closure_eq] at hy
  let src' : C(A × Pieces, A × closedDisc) := (ContinuousMap.id A).prodMap src
  have hQuot : IsQuotientMap src' :=
    (isProperMap_id.prodMap src.continuous.isProperMap).isClosedMap.isQuotientMap
      src'.continuous (Function.surjective_id.prodMap hSurj)
  have hFib : FactorsThrough dst src' := by
    rintro ⟨a,x⟩ ⟨a',y⟩ hxy
    have ha : a = a' := congrArg Prod.fst hxy
    subst a'
    have he : src x = src y := congrArg Prod.snd hxy
    rcases hPieces a x with ⟨z,hx,hx'⟩ | ⟨i,t,hx,hx'⟩ <;>
      rcases hPieces a y with ⟨w,hy,hy'⟩ | ⟨j,u,hy,hy'⟩
    · rw [hx,hy] at he
      rw [hx',hy',P.isEmbedding.injective he]
    · rw [hx,hy] at he
      exact (P.endBoundary_not_mem_range j u ⟨z,he⟩).elim
    · rw [hx,hy] at he
      exact (P.endBoundary_not_mem_range i t ⟨w,he.symm⟩).elim
    · rw [hx,hy] at he
      have h := P.endBoundary_injective (a₁ := (i,t)) (a₂ := (j,u)) he
      rw [hx',hy']
      exact congrArg (fun p : Fin (n + 1) × ChordInterval ↦ ell p.1 (a,p.2)) h
  let F := hQuot.lift ⟨dst,hDst⟩ hFib
  have hF (a : A) (q : Pieces) : F (a, src q) = dst (a,q) :=
    congrArg (fun u : C(A × Pieces, Y) ↦ u (a,q)) (hQuot.lift_comp ⟨dst,hDst⟩ hFib)
  refine ⟨F,?_,?_⟩
  · intro a z
    obtain ⟨q,hq⟩ := hSub (mem_range_self z)
    rw [← hq,hF]
    rcases hPieces a q with ⟨w,hw,hw'⟩ | ⟨i,t,hw,_⟩
    · simpa only [P.isEmbedding.injective (hw.symm.trans hq)] using hw'
    · exact (P.endBoundary_not_mem_range i t ⟨z,hq.symm.trans hw⟩).elim
  · intro a i t
    have h : src (Sum.inr ⟨i,(0,t)⟩) = P.endBoundary i t := P.endCollar_zero i t
    rw [← h,hF]
    exact hEnd a i t

end JainFirst.Floer.PolygonExpansion
