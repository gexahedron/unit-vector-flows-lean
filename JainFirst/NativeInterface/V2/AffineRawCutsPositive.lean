module

public import JainFirst.NativeInterface.V2.AffineRawSpliceComparison
import all JainFirst.NativeInterface.V2.AffineRawSpliceComparison
import all JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence

/-!
For fully positive gluing coordinates, every signed cut test is exactly
the corresponding part of the already verified affine cut. The final
raw coordinate is the actual composed embedding in its output frame.
-/

open Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def positiveCutStep (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel + 1) (a : Fin T.edges) :
    AffineCutFamily (positiveStep fuel T hT p hp hF a) := by
  let r := oneNodeScale (p a)
  have hr : 0 < r := oneNodeScale_pos (hp a)
  have hr' : r < 1 / 4 := oneNodeScale_lt _
  let A := singleAt T hT a r hr hr'
  have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he ↦ ((hp e).ne' he).elim
  have hL : A.contraction.tree.edges ≤ fuel := by
    change T.edges - 1 ≤ fuel
    omega
  exact (singleAffineCutFamily T hT a r hr hr').trans hsub
    (affineBoundedCuts fuel A.contraction.tree A.contraction.valid
      (fun e ↦ p (A.contraction.retained e).val) (fun e ↦ (hp _).le) hL)

private theorem affineBoundedCuts_heq_positiveStep (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel + 1) (hn : 0 < T.edges) :
    HEq (affineBoundedCuts (fuel + 1) T hT p (fun e ↦ (hp e).le) hF)
      (positiveCutStep fuel T hT p hp hF (lastEdge T hn)) := by
  let S := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
  have hS : S.Nonempty := ⟨lastEdge T hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp _).ne'⟩⟩
  have hall : ¬∀ e, p e = 0 := fun h ↦ (hp (lastEdge T hn)).ne' (h _)
  have h : HEq (affineBoundedCuts (fuel + 1) T hT p (fun e ↦ (hp e).le) hF)
      (positiveCutStep fuel T hT p hp hF (S.max' hS)) := by
    simp only [affineBoundedCuts, dite_eq_right hall]
    exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
  exact h.trans (dependent_apply_heq (positiveCutStep fuel T hT p hp hF) (maxPositiveEdge_eq_last hn p hp hS))

set_option maxHeartbeats 3000000 in
private theorem rawCutEval_positive (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (d : ∀ v, Domain (T.arity v)) (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges = fuel)
    (v : Fin (T.edges + 1)) (z : ℂ) (hz : z ∈ (d v).surface) :
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    let A := affineBounded fuel U hU p (fun e ↦ (hp e).le) hF.le
    let C := affineBoundedCuts fuel U hU p (fun e ↦ (hp e).le) hF.le
    let D := rawCutEval fuel T hT (fun w ↦ finiteCoordinate (d w)) (fun e ↦ oneNodeScale (p e)) v
      (outputHalfPlaneCoordinate (d v) z)
    (D.accepts ↔ z ∈ C.region v) ∧ (D.accepts →
      D.point = outputHalfPlaneCoordinate (A.contraction.tree.domain (A.contraction.vertex v)) ((A.gauge v).toFun z)) := by
  dsimp only
  induction fuel generalizing T z with
  | zero =>
    have hRegion : (affineBoundedCuts 0 (T.withComponentDomains d) (withComponentDomains_valid hT d) p
        (fun e ↦ (hp e).le) hF.le).region v = (d v).surface := by
      rw [affineBoundedCuts]
      rfl
    rw [hRegion]
    exact ⟨⟨fun _ ↦ hz, fun _ ↦ trivial⟩, fun _ ↦ rfl⟩
  | succ fuel ih =>
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    have hn : 0 < T.edges := by omega
    let a := lastEdge T hn
    let R := T.rawCutStencil hT a
    let r := oneNodeScale (p a)
    have hr : 0 < r := oneNodeScale_pos (hp a)
    have hr' : r < 1 / 4 := oneNodeScale_lt _
    have hr₂ : r < 1 / 2 := hr'.trans (by norm_num)
    let B := singleAffineContraction U hU a r hr hr₂
    let d' := T.rawSpliceDomains hT a d r hr hr₂
    let p' (e : Fin R.tree.edges) := p (R.retained e).val
    have hp' (e : Fin R.tree.edges) : 0 < p' e := hp _
    have hFuel : R.tree.edges = fuel := by
      change T.edges - 1 = fuel
      omega
    let F : AffineContraction B.contraction.tree B.contraction.valid (B.contraction.pullbackKeep {e | p e = 0}) :=
      affineBounded fuel B.contraction.tree B.contraction.valid p' (fun e ↦ (hp' e).le) hFuel.le
    let C : AffineCutFamily F :=
      affineBoundedCuts fuel B.contraction.tree B.contraction.valid p' (fun e ↦ (hp' e).le) hFuel.le
    let C₁ : AffineCutFamily B := singleAffineCutFamily U hU a r hr hr'
    have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he ↦ ((hp e).ne' he).elim
    let A := affineBounded (fuel + 1) U hU p (fun e ↦ (hp e).le) hF.le
    let C₀ := affineBoundedCuts (fuel + 1) U hU p (fun e ↦ (hp e).le) hF.le
    let Cj : AffineCutFamily (B.trans hsub F) :=
      AffineCutFamily.trans (A₁ := B) (B := F) hsub C₁ C
    have hA : A = B.trans hsub F := affineBounded_positiveStep fuel U hU p hp hF.le hn
    have hC : HEq C₀ Cj := affineBoundedCuts_heq_positiveStep fuel U hU p hp hF.le hn
    have hRegion : C₀.region v = Cj.region v := region_eq_of_heq hA hC v
    let xs : T.RawFiniteMarks := fun w ↦ finiteCoordinate (d w)
    let w₀ := outputHalfPlaneCoordinate (d v) z
    let w := R.vertex v
    let z' := (B.gauge v).toFun z
    let D := rawCutEval fuel R.tree R.valid (T.rawSpliceMarks hT a xs r)
      (fun e ↦ oneNodeScale (p' e)) w (T.rawSplicePoint hT a xs r v w₀)
    have hD : D = rawCutEval fuel R.tree R.valid (fun u ↦ finiteCoordinate (d' u))
        (fun e ↦ oneNodeScale (p' e)) w (outputHalfPlaneCoordinate (d' w) z') := by
      dsimp only [D, xs, w₀, d', w, z']
      rw [rawSpliceMarks_eq_finiteCoordinates T hT a d r hr hr₂, rawSplicePoint_eq_actualFrame T hT a d r hr hr₂ v hz]
      dsimp only [rawSpliceDomains, B, R, rawCutStencil]
      rfl
    have hTail (hS : z' ∈ (d' w).surface) :
        (D.accepts ↔ z' ∈ C.region w) ∧ (D.accepts →
          D.point = outputHalfPlaneCoordinate (F.contraction.tree.domain (F.contraction.vertex w)) ((F.gauge w).toFun z')) := by
      rw [hD]
      exact ih R.tree R.valid d' p' hp' hFuel w z' hS
    have hHere : T.rawSpliceAccepts hT a xs r v w₀ ↔ z ∈ C₁.region v :=
      rawSpliceAccepts_iff_actualCut T hT a d r hr hr' v hz
    have hDen : T.rawSpliceDenominators hT a xs := rawSpliceDenominators_finiteCoordinates T hT a d
    simp only [rawCutEval, dite_eq_left hn]
    change ((T.rawSpliceDenominators hT a xs ∧ T.rawSpliceAccepts hT a xs r v w₀ ∧ D.accepts) ↔
        z ∈ C₀.region v) ∧
      ((T.rawSpliceDenominators hT a xs ∧ T.rawSpliceAccepts hT a xs r v w₀ ∧ D.accepts) →
        D.point = outputHalfPlaneCoordinate (A.contraction.tree.domain (A.contraction.vertex v)) ((A.gauge v).toFun z))
    constructor
    · rw [hRegion]
      change (T.rawSpliceDenominators hT a xs ∧ T.rawSpliceAccepts hT a xs r v w₀ ∧ D.accepts) ↔
        z ∈ C₁.region v ∧ z' ∈ C.region w
      constructor
      · rintro ⟨_, hcut, hD⟩
        have hc := hHere.mp hcut
        exact ⟨hc, (hTail (C₁.mapsTo v hc)).1.mp hD⟩
      · rintro ⟨hcut, hR⟩
        exact ⟨hDen, hHere.mpr hcut, (hTail (C₁.mapsTo v hcut)).1.mpr hR⟩
    · rintro ⟨_, hcut, hD⟩
      rw [hA]
      exact (hTail (C₁.mapsTo v (hHere.mp hcut))).2 hD

/-- The signed cut evaluator agrees with the actual positive contraction
for arbitrary moving representatives at the given fibre. -/
theorem rawCutEval_positive_geometry (T : DomainTree O) (hT : T.Valid)
    (d : ∀ v, Domain (T.arity v)) {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)
    (v : Fin (T.edges + 1)) (z : ℂ) (hz : z ∈ (d v).surface) :
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    let A := U.affineContract hU p (fun e ↦ (hp e).le)
    let C := U.affineCutFamily hU p (fun e ↦ (hp e).le)
    let D := rawCutEval T.edges T hT (fun w ↦ finiteCoordinate (d w)) (fun e ↦ oneNodeScale (p.1 e)) v
      (outputHalfPlaneCoordinate (d v) z)
    (D.accepts ↔ z ∈ C.region v) ∧ (D.accepts →
      D.point = outputHalfPlaneCoordinate (A.contraction.tree.domain (A.contraction.vertex v)) ((A.gauge v).toFun z)) :=
  rawCutEval_positive T.edges T hT d p.1 hp rfl v z hz

end JainFirst.NativeInterface.V2.DomainTree
