module

public import JainFirst.NativeInterface.V2.AffineCornerClusters
import all JainFirst.NativeInterface.V2.AffineCornerClusters
import all JainFirst.NativeInterface.V2.AffineCornerMarkerLimits
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import JainFirst.Floer.V4.RelativeRescaling

/-!
Every finite cluster has the actual external endpoints of its surviving
flag. Their inherited labels determine both adjacent limiting sides.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

private theorem flagRightCoordinate_nodal (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (e : Fin T.edges) :
    T.flagRightCoordinate hT q (T.nodalInput e) =
      T.edgeAnchor e + T.edgeDilation hT q e * T.assembledWidth hT q e.succ := by
  let h : ∃ f, T.nodalInput f = T.nodalInput e := ⟨e,rfl⟩
  rw [flagRightCoordinate, dite_eq_left h, nodalInput_injective hT h.choose_spec]
  rfl

private theorem absoluteCoordinate_mono (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (hq : ∀ e, 0 ≤ q e) (v : Fin (T.edges + 1)) : Monotone (T.absoluteCoordinate hT q v) := by
  intro x y h
  let s := (T.affinePathCoefficients hT q v).1
  let t := (T.affinePathCoefficients hT q v).2
  have H : s*x ≤ s*y := mul_le_mul_of_nonneg_left h (affinePathScale_nonneg T hT q hq v)
  change s*x+t ≤ s*y+t
  linarith only [H]

private theorem limitFlag_external_bounds {a w : Fin (T.edges + 1)} (Q : DownPath T a w)
    (hT : T.Valid) (p q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e)
    (j : Fin (T.arity w)) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput) :
    let x := (Q.limitFlag hT p j hj).val
    let u : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
    T.affineExternalCoordinate hT q (T.leftmostExternal hT x) ≤ T.affineExternalCoordinate hT q u ∧
      T.affineExternalCoordinate hT q u ≤ T.affineExternalCoordinate hT q (T.rightmostExternal hT x) := by
  dsimp only
  induction Q with
  | nil w =>
    change T.affineExternalCoordinate hT q (T.leftmostExternal hT ⟨w,j⟩) ≤ T.affineExternalCoordinate hT q ⟨⟨w,j⟩,hj⟩ ∧
      T.affineExternalCoordinate hT q ⟨⟨w,j⟩,hj⟩ ≤ T.affineExternalCoordinate hT q (T.rightmostExternal hT ⟨w,j⟩)
    have h : ¬∃ e, T.nodalInput e = (⟨w,j⟩ : T.InputFlag) := fun ⟨e,he⟩ ↦ hj ⟨e,he⟩
    rw [leftmostExternal, rightmostExternal, dite_eq_right h, dite_eq_right h]
    exact ⟨le_rfl,le_rfl⟩
  | cons e he Q ih =>
    change let x := (if hz : p e = 0 then keptNodalInput hT ⟨e,hz⟩
      else Q.limitFlag hT p j hj).val
      let u : T.ExternalInput := ⟨⟨_,j⟩,hj⟩
      T.affineExternalCoordinate hT q (T.leftmostExternal hT x) ≤ T.affineExternalCoordinate hT q u ∧
        T.affineExternalCoordinate hT q u ≤ T.affineExternalCoordinate hT q (T.rightmostExternal hT x)
    dsimp only
    split
    · let z := finiteCoordinate (T.domain _) j
      have hz := finiteCoordinate_mem_subtreeInterval T hT q hq _ j
      have hu := Q.coordinate_mem_subtreeInterval hT q hq hz
      have hl := (edgeCoordinate_bounds T hT q hq e hu).1
      have hUpper : T.edgeCoordinate hT q e (Q.coordinate hT q z) ≤ T.flagRightCoordinate hT q (T.nodalInput e) := by
        rw [flagRightCoordinate_nodal T hT q e]
        let a := T.firstFiniteCoordinate hT e.succ
        let w := T.assembledWidth hT q e.succ
        let s := T.edgeDilation hT q e
        have h := hu.2
        change Q.coordinate hT q z ≤ a+w at h
        have H : s*(Q.coordinate hT q z-a) ≤ s*w := mul_le_mul_of_nonneg_left (by linarith only [h])
          (edgeDilation_nonneg T hT q hq e)
        change T.edgeAnchor e + s*(Q.coordinate hT q z-a) ≤ T.edgeAnchor e + s*w
        linarith only [H]
      have H := (Q.absolute_coordinate hT q z).trans (absoluteCoordinate_child T hT q e (Q.coordinate hT q z))
      change T.absoluteFlagCoordinate hT q (T.leftmostExternal hT (T.nodalInput e)).val ≤ T.absoluteCoordinate hT q _ z ∧
        T.absoluteCoordinate hT q _ z ≤
          T.absoluteFlagCoordinate hT q (T.rightmostExternal hT (T.nodalInput e)).val
      rw [leftmostExternal_absoluteCoordinate, rightmostExternal_absoluteCoordinate, H]
      exact ⟨absoluteCoordinate_mono T hT q hq _ hl, absoluteCoordinate_mono T hT q hq _ hUpper⟩
    · exact ih j hj

private theorem finite_cluster_flag (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (i : Fin ((T.affineContract hT p hp).contraction.tree.arity v)) (x : T.ExternalInput)
    (hmark : Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture (T.affineParentExternalIndex hT (seq k) (hseq k) x).succ))
      atTop (𝓝 (((T.affineContract hT p hp).contraction.tree.domain v).puncture i.succ))) :
    let A := T.affineContract hT p hp
    ∃ P : DownPath T (A.contraction.origin v) x.val.1,
      A.contraction.inputs (P.limitFlag hT p.1 x.val.2 x.property) = ⟨v,i⟩ := by
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  rcases external_mark_descendant_or_output T hT p hp seq hseq hlim v
    (A.contraction.origin v) x.val.1 rfl x.val.2 x.property with hPath | H
  · obtain ⟨P⟩ := hPath
    refine ⟨P, ?_⟩
    let y := A.contraction.inputs (P.limitFlag hT p.1 x.val.2 x.property)
    have hy : y.1 = v := (A.contraction.input_vertex _).trans
      ((P.limitFlag_fibre hT p hp x.val.2 x.property).trans (A.contraction.vertex_origin v))
    let j := Fin.cast (congrArg U.arity hy) y.2
    have hv : U.inputPoint y = (U.domain v).puncture j.succ :=
      TwoEdgeCorner.puncture_eq_of_heq_domains (congrArg U.arity hy) (dependent_apply_heq U.domain hy) rfl
    have h := marker_limit_descendantFlag T hT p hp seq hseq hlim v x.val.1 x.val.2 x.property P
    have hEq : U.inputPoint y = (U.domain v).puncture i.succ := tendsto_nhds_unique h hmark
    rw [hv] at hEq
    have hI := (V4.polygonDomain_puncture_injective (U.domain v)) hEq
    have hJ : j = i := Fin.succ_injective _ hI
    exact dependentFin_ext U.arity hy (congrArg Fin.val hJ)
  · have hFalse := (V4.polygonDomain_puncture_injective (U.domain v)) (tendsto_nhds_unique hmark H)
    exact ((Fin.succ_ne_zero i) hFalse).elim

/-- All marks of a finite cluster lie between the original flag's exact
leftmost and rightmost external inputs in the ordered parent. -/
theorem affineCorner_finiteCluster_bounds (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (i : Fin ((T.affineContract hT p hp).contraction.tree.arity v)) (j : Fin T.sewnArity)
    (hmark : Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture j.succ))
      atTop (𝓝 (((T.affineContract hT p hp).contraction.tree.domain v).puncture i.succ))) :
    let A := T.affineContract hT p hp
    let x := A.contraction.inputs.symm ⟨v,i⟩
    let q := T.unitSewingParameter b
    let J := T.affineParentExternalIndex hT q (T.unitSewingParameter_positive b)
    J (T.leftmostExternal hT x.val) ≤ j ∧ j ≤ J (T.rightmostExternal hT x.val) := by
  let A := T.affineContract hT p hp
  let x := A.contraction.inputs.symm ⟨v,i⟩
  let q := T.unitSewingParameter b
  let hq := T.unitSewingParameter_positive b
  let J := T.affineParentExternalIndex hT q hq
  let y := J.symm j
  have hIndex (k : ℕ) : T.affineParentExternalIndex hT (seq k) (hseq k) y = j :=
    (congrFun (congrArg Equiv.toFun (T.affineParentExternalIndex_eq hT (seq k) q (hseq k) hq)) y).trans
      (J.apply_symm_apply j)
  have H : Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture (T.affineParentExternalIndex hT (seq k) (hseq k) y).succ))
      atTop (𝓝 ((A.contraction.tree.domain v).puncture i.succ)) :=
    hmark.congr (fun k ↦ by rw [hIndex k])
  obtain ⟨P,hP⟩ := finite_cluster_flag T hT p hp seq hseq hlim v i y H
  have hX : P.limitFlag hT p.1 y.val.2 y.property = x :=
    A.contraction.inputs.injective (hP.trans (A.contraction.inputs.apply_symm_apply ⟨v,i⟩).symm)
  have hB := limitFlag_external_bounds P hT p.1 q.1 (fun e ↦ (hq e).le) y.val.2 y.property
  dsimp only at hB
  rw [hX] at hB
  simp only [affineExternalCoordinate_eq T hT q hq] at hB
  have hY : T.affineParentExternalIndex hT q hq y = j := J.apply_symm_apply j
  rw [hY] at hB
  exact ⟨(coordinate_strictMono _).le_iff_le.1 hB.1, (coordinate_strictMono _).le_iff_le.1 hB.2⟩

end JainFirst.NativeInterface.V2.DomainTree

