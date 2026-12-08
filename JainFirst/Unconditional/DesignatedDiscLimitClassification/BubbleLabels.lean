module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BoundarySamples
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.NativeNullaryExclusion
import all JainFirst.NativeInterface.V2.Boundary

/-! A disc cannot introduce an unrelated Lagrangian label into the
actual unary limiting building. Its own original marked arc is read
at one point away from its finitely many actual nodes. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DesignatedBrokenPairLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem native_disc_bubble_label_is_literal_side
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u B)
    (v : Fin (B.val.edges+1)) (k : O) (d : HolomorphicDisc I (L k) (J k))
    (hd : B.val.component v = .disc k d) : k = X 0 ∨ k = X 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hSide,_,_,_⟩ := h
  let W := nativeBoundarySamples_disc (D := D) k d
  have hP : Injective W.point := by
    intro s t he
    apply W.x_injective
    apply Complex.ofReal_injective
    apply OnePoint.coe_injective
    exact smul_left_cancel W.gauge (by rw [W.point_eq,W.point_eq,he])
  obtain ⟨p,hp⟩ := ((building_node_flags_finite B v).preimage hP.injOn).exists_notMem
  let q := W.point p
  have hQ : q ∈ smoothBuildingLocus D J B v := by
    refine ⟨?_,fun e p₀ q₀ he ↦ ⟨?_,?_⟩⟩
    · rw [hd]
      exact W.point_source p
    · exact fun hV hM ↦ hp ⟨e,p₀,q₀,he,Or.inl ⟨hV,hM⟩⟩
    · exact fun hV hM ↦ hp ⟨e,p₀,q₀,he,Or.inr ⟨hV,hM⟩⟩
  have hLabel : (q : OnePoint ℂ) ∈ (B.val.component v).side D J k := by
    rw [hd]
    exact W.point_side p
  have h := hSide v k {q} isCompact_singleton (singleton_subset_iff.2 hQ)
    (fun p hp ↦ (mem_singleton_iff.1 hp).symm ▸ hLabel)
  obtain ⟨m,hm⟩ := h.exists
  obtain ⟨j,hj,_⟩ := hm q (mem_singleton _)
  fin_cases j
  · exact Or.inr hj.symm
  · exact Or.inl hj.symm

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_disc_bubble_label_is_literal_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_disc_bubble_label_is_literal_side
