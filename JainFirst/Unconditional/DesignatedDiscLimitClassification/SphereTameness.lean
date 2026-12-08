module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BubbleLeaf
public import JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.Boundary

/-! Tameness of the actual frozen spherical structures is propagated through
the native node equalities. A bad sphere cannot touch a tame component, and
cannot have a breaking edge at all. No assumption on the root is necessary. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- Every native frozen spherical structure is tamed by the original form.
Starting at any main component, the node equalities enforce tameness on
the *whole* tangent bundle of every sphere (not just at its node image). -/
theorem native_sphere_tame_of_connected_actual_nodes
    (B : ParametrizedBuilding D J) (hJ : ∀ a, form.Tames (J a))
    (hMain : ∃ v, 0 < ((B.val.component v).ends D J).length) :
    ∀ (v : Fin (B.val.edges+1)) (a : O) (Q : SmoothAlmostComplexStructure I M)
      (u : Floer.HolomorphicSphere Q), B.val.component v = .sphere a Q u → form.Tames Q := by
  let Good (v : Fin (B.val.edges+1)) : Prop :=
    ∀ w ∈ (B.val.component v).source D J, ∀ (x : M) (p : TangentSpace I x), p ≠ 0 →
      0 < form.eval₂ x p ((B.val.component v).structure D J w x p)
  have hTameMain {v : Fin (B.val.edges+1)}
      (h : 0 < ((B.val.component v).ends D J).length) : Good v := by
    cases he : B.val.component v with
    | main n X i o d f =>
      unfold Good
      rw [he]
      rintro _ ⟨w,hw,rfl⟩ x p hp
      exact SmoothTwoForm.tames_iff.mp ((D.polygonData n X d).compatible w hw).tames x p hp
    | disc a f => simp only [he,BuildingComponent.ends,List.length_nil,lt_self_iff_false] at h
    | sphere a Q f => simp only [he,BuildingComponent.ends,List.length_nil,lt_self_iff_false] at h
  have hGood : ∃ v, Good v := by
    obtain ⟨v,hv⟩ := hMain
    exact ⟨v,hTameMain hv⟩
  have badSphere (v : Fin (B.val.edges+1)) (hv : ¬Good v) :
      ∃ (a : O) (Q : SmoothAlmostComplexStructure I M) (u : Floer.HolomorphicSphere Q), B.val.component v = .sphere a Q u := by
    cases he : B.val.component v with
    | main n X i o d f =>
      exfalso
      apply hv
      apply hTameMain
      simp [he,BuildingComponent.ends]
    | disc a f =>
      exfalso
      apply hv
      unfold Good
      rw [he]
      intro w _ x p hp
      exact SmoothTwoForm.tames_iff.mp (hJ a) x p hp
    | sphere a Q f => exact ⟨a,Q,f,rfl⟩
  have good_of_one (v : Fin (B.val.edges+1)) (hv : ¬Good v) (w : OnePoint ℂ)
      (hg : ∀ (x : M) (p : TangentSpace I x), p ≠ 0 →
        0 < form.eval₂ x p ((B.val.component v).structure D J w x p)) : Good v := by
    obtain ⟨a,Q,u,he⟩ := badSphere v hv
    unfold Good
    rw [he] at hg ⊢
    exact fun _ _ ↦ hg
  have hall : ∀ v, Good v := by
    classical
    by_contra! h
    obtain ⟨e,he⟩ := native_tree_has_cross_colour_edge B.val.parent Good B.property.1 hGood h
    have hv := B.property.2.1 e
    cases hl : B.val.link e with
    | breaking i j =>
      rw [hl] at hv
      obtain ⟨_,_,q,hp,hc⟩ := hv
      exact he.elim
        (fun he ↦ he.2 (hTameMain ((Nat.zero_le j).trans_lt
          (List.getElem?_eq_some_iff.1 hc).choose)))
        (fun he ↦ he.1 (hTameMain ((Nat.zero_le i).trans_lt
          (List.getElem?_eq_some_iff.1 hp).choose)))
    | node p q =>
      rw [hl] at hv
      obtain ⟨hp,hq,_,_,_,hSame⟩ := hv
      rcases he with ⟨hL,hR⟩ | ⟨hL,hR⟩
      · apply hR (good_of_one e.succ hR q _)
        intro x v hv
        rw [← hSame x]
        exact hL p hp x v hv
      · apply hL (good_of_one (B.val.parent e) hL p _)
        intro x v hv
        rw [hSame x]
        exact hR q hq x v hv
  intro v a Q u hv
  have ht := hall v
  unfold Good at ht
  rw [hv] at ht
  exact SmoothTwoForm.tames_iff.mpr (ht OnePoint.infty (mem_univ _))

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_sphere_tame_of_connected_actual_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_sphere_tame_of_connected_actual_nodes
