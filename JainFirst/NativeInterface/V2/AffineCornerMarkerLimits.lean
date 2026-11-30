module

public import JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
public import JainFirst.NativeInterface.V2.AffineTreeBranchBounds
public import JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineFibreOriginGauge
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.NestedChainPlumbing
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
Every full parent mark has a pointwise limit in each exact affine corner
gauge. A descendant mark limits to its first retained input; marks in other
branches limit to the reference output.
-/

open Complex Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

private theorem affineCornerOrigin_real (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) (x : ℝ) :
    let A := T.affineContract hT p hp
    let a := A.contraction.origin v
    (A.gauge a).toFun ((outputFrame (T.domain a)).invFun (realBoundaryPoint x)) =
      (outputFrame (A.contraction.tree.domain v)).invFun (realBoundaryPoint x) := by
  let A := T.affineContract hT p hp
  let a := A.contraction.origin v
  let L := outputFrame (T.domain a)
  let R := outputFrame (A.contraction.tree.domain v)
  have h := realBoundaryPoint_mem_closed x
  have H := affineContract_origin_gauge T hT p hp v (L.mapsTo_closed_inv h)
  change (A.gauge a).toFun (L.invFun (realBoundaryPoint x)) =
    R.invFun (L.toFun (L.invFun (realBoundaryPoint x))) at H
  rw [L.inverse.2 h] at H
  exact H

private theorem affineCornerPulledCoordinate_pathEq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) (x : T.ExternalInput)
    {l : Fin (T.edges + 1)}
    (P : DownPath T l ((T.affineContract hT p hp).contraction.origin v))
    (Q : DownPath T l x.val.1) :
    P.coordinate hT q.1 (T.affineCornerPulledCoordinate hT p q hp hq v (T.affineParentExternalIndex hT q hq x)) =
      Q.coordinate hT q.1 (finiteCoordinate (T.domain x.val.1) x.val.2) := by
  let A := T.affineContract hT p hp
  let w := x.val.1
  let a := A.contraction.origin v
  let E := T.affinePathCoefficients hT q.1 a
  let u := T.affineCornerPulledCoordinate hT p q hp hq v (T.affineParentExternalIndex hT q hq x)
  let z := finiteCoordinate (T.domain w) x.val.2
  have hS : E.1 ≠ 0 := (affinePathScale_pos T hT q.1 hq a).ne'
  have hAbs : T.absoluteCoordinate hT q.1 a u = T.absoluteCoordinate hT q.1 w z := by
    change E.1 * ((finiteCoordinate (T.affineParentDomain hT q hq) (T.affineParentExternalIndex hT q hq x) -
      E.2) / E.1) + E.2 = T.affineExternalCoordinate hT q.1 x
    rw [← affineExternalCoordinate_eq T hT q hq x]
    field_simp [hS]
    ring
  have H := (P.absolute_coordinate hT q.1 u).symm.trans (hAbs.trans (Q.absolute_coordinate hT q.1 z))
  let F := T.affinePathCoefficients hT q.1 l
  change F.1 * (P.coordinate hT q.1 u) + F.2 = F.1 * (Q.coordinate hT q.1 z) + F.2 at H
  exact mul_left_cancel₀ (affinePathScale_pos T hT q.1 hq l).ne' (add_right_cancel H)

private theorem realBoundaryPoint_tendsto_of_ratio (s n : ℕ → ℝ) (c d : ℝ)
    (hs : ∀ k, s k ≠ 0) (hs₀ : Tendsto s atTop (𝓝 0)) (hn : Tendsto n atTop (𝓝 d))
    (hd : d ≠ 0) :
    Tendsto (fun k ↦ realBoundaryPoint (c + n k / s k)) atTop (𝓝 1) := by
  have hN : Tendsto (fun k ↦ ((n k : ℝ) : ℂ)) atTop (𝓝 (d : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hn
  have hS : Tendsto (fun k ↦ ((s k : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hs₀
  have h₁ : Tendsto (fun k ↦ (n k : ℂ) + (s k : ℂ) * ((c : ℂ) - I)) atTop (𝓝 (d : ℂ)) := by
    simpa only [zero_mul, add_zero] using hN.add (hS.mul_const ((c : ℂ) - I))
  have h₂ : Tendsto (fun k ↦ (n k : ℂ) + (s k : ℂ) * ((c : ℂ) + I)) atTop (𝓝 (d : ℂ)) := by
    simpa only [zero_mul, add_zero] using hN.add (hS.mul_const ((c : ℂ) + I))
  have hD : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd
  have H := h₁.div h₂ hD
  rw [div_self hD] at H
  apply H.congr
  intro k
  let a := ((s k : ℝ) : ℂ)
  let b := ((n k : ℝ) : ℂ)
  have ha : a ≠ 0 := ofReal_ne_zero.mpr (hs k)
  have hNum : (((c : ℂ) + b / a) - I) * a = b + a * ((c : ℂ) - I) := by
    field_simp [ha]
    ring
  have hDen : (((c : ℂ) + b / a) + I) * a = b + a * ((c : ℂ) + I) := by
    field_simp [ha]
    ring
  unfold realBoundaryPoint
  push_cast
  change (b + a * ((c : ℂ) - I)) / (b + a * ((c : ℂ) + I)) =
    ((c : ℂ) + b / a - I) / ((c : ℂ) + b / a + I)
  rw [← hNum, ← hDen, mul_div_mul_right _ _ ha]

private theorem sewingParameter_coordinates_tendsto (T : DomainTree O) {b : ℕ}
    {seq : ℕ → SewingParameters T.edges b} {p : SewingParameters T.edges b}
    (h : Tendsto seq atTop (𝓝 p)) (e : Fin T.edges) :
    Tendsto (fun k ↦ (seq k).1 e) atTop (𝓝 (p.1 e)) :=
  ((continuous_apply e).comp continuous_fst).continuousAt.tendsto.comp h

private theorem origin_path_dilation_zero (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) {l : Fin (T.edges + 1)}
    (P : DownPath T l ((T.affineContract hT p hp).contraction.origin v))
    (hl : l ≠ (T.affineContract hT p hp).contraction.origin v) : P.dilation hT p.1 = 0 := by
  let A := (T.affineContract hT p hp).contraction
  cases v using Fin.cases with
  | zero =>
    have h : l ≤ A.origin 0 := P.start_le_end hT
    rw [A.origin_zero] at h hl
    exact (hl (le_antisymm h (Fin.zero_le _))).elim
  | succ e =>
    let f := (A.retained e).val
    have he : f.succ = A.origin e.succ := (A.origin_succ e).symm
    exact P.dilation_zero hT p.1 f (P.incoming_mem f he hl) (A.retained e).property

private theorem marker_limit_descendantFlag (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (w : Fin (T.edges + 1)) (j : Fin (T.arity w)) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput)
    (Q : DownPath T ((T.affineContract hT p hp).contraction.origin v) w) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
    Tendsto
      (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
        ((T.affineParentDomain hT (seq k) (hseq k)).puncture
          (T.affineParentExternalIndex hT (seq k) (hseq k) x).succ)) atTop
      (𝓝 (U.inputPoint (A.contraction.inputs (Q.limitFlag hT p.1 j hj)))) := by
  dsimp only
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  let R := outputFrame (U.domain v)
  let a := A.contraction.origin v
  let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
  let c := finiteCoordinate (T.domain w) j
  let y := A.contraction.inputs (Q.limitFlag hT p.1 j hj)
  have hPoint : R.invFun (realBoundaryPoint (Q.coordinate hT p.1 c)) = U.inputPoint y := by
    have H := Q.limitFlag_puncture hT p hp j hj
    have hOrigin := affineCornerOrigin_real T hT p hp v (Q.coordinate hT p.1 c)
    exact hOrigin.symm.trans H
  have hC := Q.coordinate_tendsto hT (fun k ↦ (seq k).1) p.1 hp
    (sewingParameter_coordinates_tendsto T hlim) (fun _ ↦ c) c tendsto_const_nhds
  have H := (outputFrame_invFun_isometry (U.domain v)).continuous.continuousAt.tendsto.comp
    (NestedChainPlumbing.realBoundaryPoint_continuous.continuousAt.tendsto.comp hC)
  change Tendsto (fun k ↦ R.invFun (realBoundaryPoint (Q.coordinate hT (seq k).1 c)))
    atTop (𝓝 (R.invFun (realBoundaryPoint (Q.coordinate hT p.1 c)))) at H
  rw [hPoint] at H
  refine H.congr (fun k ↦ ?_)
  let q := seq k
  let hq := hseq k
  let j' := T.affineParentExternalIndex hT q hq x
  have hE := affineCornerPulledCoordinate_pathEq T hT p q hp hq v x (.nil a) Q
  change T.affineCornerPulledCoordinate hT p q hp hq v j' = Q.coordinate hT q.1 c at hE
  exact (congrArg (R.invFun ∘ realBoundaryPoint) hE.symm).trans
    (T.affineCornerPulledCoordinate_puncture hT p q hp hq v j').symm

private theorem marker_limit_from_other_branch (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (x : T.ExternalInput) {l : Fin (T.edges + 1)}
    (P : DownPath T l ((T.affineContract hT p hp).contraction.origin v))
    (Q : DownPath T l x.val.1)
    (hl : l ≠ (T.affineContract hT p hp).contraction.origin v)
    (hDistinct : Q.coordinate hT p.1 (finiteCoordinate (T.domain x.val.1) x.val.2) ≠
      P.coordinate hT p.1 (T.firstFiniteCoordinate hT ((T.affineContract hT p hp).contraction.origin v))) :
    let A := T.affineContract hT p hp
    Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture
        (T.affineParentExternalIndex hT (seq k) (hseq k) x).succ))
      atTop (𝓝 ((A.contraction.tree.domain v).puncture 0)) := by
  dsimp only
  let A := T.affineContract hT p hp
  let m := A.contraction.tree.domain v
  let R := outputFrame m
  let a := A.contraction.origin v
  let c := T.firstFiniteCoordinate hT a
  let z := finiteCoordinate (T.domain x.val.1) x.val.2
  let s (k : ℕ) := P.dilation hT (seq k).1
  let n (k : ℕ) := Q.coordinate hT (seq k).1 z - P.coordinate hT (seq k).1 c
  let d := Q.coordinate hT p.1 z - P.coordinate hT p.1 c
  have hd : d ≠ 0 := sub_ne_zero.mpr hDistinct
  have hs (k : ℕ) : s k ≠ 0 :=
    (P.dilation_pos hT (seq k).1 (fun e ↦ (hseq k e).le) (fun e _ ↦ hseq k e)).ne'
  have hs₀ : Tendsto s atTop (𝓝 0) := by
    have h := P.dilation_tendsto hT (fun k ↦ (seq k).1) p.1 hp (sewingParameter_coordinates_tendsto T hlim)
    rw [origin_path_dilation_zero T hT p hp v P hl] at h
    exact h
  have hPt := P.coordinate_tendsto hT (fun k ↦ (seq k).1) p.1 hp
    (sewingParameter_coordinates_tendsto T hlim) (fun _ ↦ c) c tendsto_const_nhds
  have hQt := Q.coordinate_tendsto hT (fun k ↦ (seq k).1) p.1 hp
    (sewingParameter_coordinates_tendsto T hlim) (fun _ ↦ z) z tendsto_const_nhds
  have H := (outputFrame_invFun_isometry m).continuous.continuousAt.tendsto.comp
    (realBoundaryPoint_tendsto_of_ratio s n c d hs hs₀ (hQt.sub hPt) hd)
  change Tendsto (fun k ↦ R.invFun (realBoundaryPoint (c + n k / s k))) atTop (𝓝 (R.invFun 1)) at H
  have hOutput : R.invFun 1 = m.puncture 0 := by
    rw [← outputFrame_output m, R.inverse.1 (sphere_subset_closedBall (m.puncture_mem_discBoundary 0))]
  rw [hOutput] at H
  refine H.congr (fun k ↦ ?_)
  let q := seq k
  let hq := hseq k
  let j := T.affineParentExternalIndex hT q hq x
  let u := T.affineCornerPulledCoordinate hT p q hp hq v j
  have hE := affineCornerPulledCoordinate_pathEq T hT p q hp hq v x P Q
  have h := P.coordinate_sub hT q.1 u c
  change P.coordinate hT q.1 u = Q.coordinate hT q.1 z at hE
  rw [hE] at h
  have hu : c + n k / s k = u := by
    have hdiv : n k / s k = u - c := (div_eq_iff (hs k)).2 (by
      change n k = s k * (u - c) at h
      linarith only [h])
    rw [hdiv]
    ring
  rw [hu]
  exact (T.affineCornerPulledCoordinate_puncture hT p q hp hq v j).symm

private theorem external_mark_descendant_or_output (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (a w : Fin (T.edges + 1)) (ha : a = (T.affineContract hT p hp).contraction.origin v)
    (j : Fin (T.arity w)) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput) :
    let A := T.affineContract hT p hp
    let m := A.contraction.tree.domain v
    let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
    Nonempty (DownPath T (A.contraction.origin v) w) ∨ Tendsto
      (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
        ((T.affineParentDomain hT (seq k) (hseq k)).puncture
          (T.affineParentExternalIndex hT (seq k) (hseq k) x).succ)) atTop (𝓝 (m.puncture 0)) := by
  dsimp only
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  obtain ⟨l,F⟩ := DownPath.fork (DownPath.fromRoot T hT a) (DownPath.fromRoot T hT w)
  cases F with
  | left Q =>
    subst a
    exact Or.inl ⟨Q⟩
  | right e he P =>
    let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
    let c := T.firstFiniteCoordinate hT a
    let z := finiteCoordinate (T.domain w) j
    have hlt : w < a := (he ▸ hT.2.1 e).trans_le (P.start_le_end hT)
    have hc : c ∈ T.subtreeInterval hT p.1 a :=
      finiteCoordinate_mem_subtreeInterval T hT p.1 hp a ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 a)⟩
    have hp' := P.coordinate_mem_subtreeInterval hT p.1 hp hc
    let i := Fin.cast (congrArg T.arity he.symm) j
    have hNe : i ≠ T.slot e := fun heq ↦ hj ⟨e,
      dependentFin_ext T.arity he (congrArg Fin.val heq).symm⟩
    have hMark : finiteCoordinate (T.domain (T.parent e)) i = z :=
      finiteCoordinate_eq_of_heq (congrArg T.arity he) (dependent_apply_heq T.domain he) rfl
    have H := edgeCoordinate_ne_other_input T hT p.1 hp e hp' i hNe
    rw [hMark] at H
    apply Or.inr
    subst a
    exact marker_limit_from_other_branch T hT p hp seq hseq hlim v x (.cons e he P) (.nil w) hlt.ne H.symm
  | split e f he hf hne P Q =>
    let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
    let c := T.firstFiniteCoordinate hT a
    let z := finiteCoordinate (T.domain w) j
    have hlt : l < a := (he ▸ hT.2.1 e).trans_le (P.start_le_end hT)
    have hc : c ∈ T.subtreeInterval hT p.1 a :=
      finiteCoordinate_mem_subtreeInterval T hT p.1 hp a ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 a)⟩
    have hz : z ∈ T.subtreeInterval hT p.1 w := finiteCoordinate_mem_subtreeInterval T hT p.1 hp w j
    have hp' := P.coordinate_mem_subtreeInterval hT p.1 hp hc
    have hq' := Q.coordinate_mem_subtreeInterval hT p.1 hp hz
    have H := edgeCoordinate_ne_other_branch T hT p.1 hp f e (hf.trans he.symm) hne.symm hq' hp'
    apply Or.inr
    subst a
    exact marker_limit_from_other_branch T hT p hp seq hseq hlim v x (.cons e he P) (.cons f hf Q) hlt.ne H

/-- Every pulled parent puncture in the actual mixed corner gauge converges
to a puncture of that exact corner component. -/
theorem affineCorner_puncture_has_limit (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) (i : Fin (T.sewnArity + 1)) :
    let A := T.affineContract hT p hp
    let m := A.contraction.tree.domain v
    ∃ j : Fin (A.contraction.tree.arity v + 1),
      Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
        ((T.affineParentDomain hT (seq k) (hseq k)).puncture i)) atTop (𝓝 (m.puncture j)) := by
  dsimp only
  let A := T.affineContract hT p hp
  let m := A.contraction.tree.domain v
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact ⟨0, tendsto_const_nhds.congr (fun k ↦ (T.affineCornerGauge_output hT p (seq k) hp (hseq k) v).symm)⟩
  · let q := T.unitSewingParameter b
    let hq := T.unitSewingParameter_positive b
    let J := T.affineParentExternalIndex hT q hq
    let x := J.symm j
    have hIndex (k : ℕ) : T.affineParentExternalIndex hT (seq k) (hseq k) x = j :=
      (congrFun (congrArg Equiv.toFun (T.affineParentExternalIndex_eq hT (seq k) q (hseq k) hq)) x).trans
        (J.apply_symm_apply j)
    rcases external_mark_descendant_or_output T hT p hp seq hseq hlim v
      (A.contraction.origin v) x.val.1 rfl x.val.2 x.property with hPath | h
    · obtain ⟨Q⟩ := hPath
      let y := A.contraction.inputs (Q.limitFlag hT p.1 x.val.2 x.property)
      have hy : y.1 = v := (A.contraction.input_vertex _).trans
        ((Q.limitFlag_fibre hT p hp x.val.2 x.property).trans (A.contraction.vertex_origin v))
      let l := Fin.cast (congrArg A.contraction.tree.arity hy) y.2
      have hv : A.contraction.tree.inputPoint y = m.puncture l.succ :=
        TwoEdgeCorner.puncture_eq_of_heq_domains (congrArg A.contraction.tree.arity hy)
          (dependent_apply_heq A.contraction.tree.domain hy) rfl
      have H := marker_limit_descendantFlag T hT p hp seq hseq hlim v x.val.1 x.val.2 x.property Q
      change Tendsto _ atTop (𝓝 (A.contraction.tree.inputPoint y)) at H
      rw [hv] at H
      exact ⟨l.succ, H.congr fun k ↦ by rw [hIndex k]⟩
    · exact ⟨0, h.congr fun k ↦ by rw [hIndex k]⟩

end JainFirst.NativeInterface.V2.DomainTree

