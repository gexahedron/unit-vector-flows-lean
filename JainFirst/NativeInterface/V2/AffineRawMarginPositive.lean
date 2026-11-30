module

public import JainFirst.NativeInterface.V2.AffineRawMarginRegularity
public import JainFirst.NativeInterface.V2.AffineTreeMarginCuts
public import JainFirst.NativeInterface.V2.AffineSignedRegionGeometry
import all JainFirst.NativeInterface.V2.AffineRawMarginRegularity
import all JainFirst.NativeInterface.V2.AffineTreeMarginCuts
import all JainFirst.NativeInterface.V2.AffineSignedRegionGeometry
import all JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.AffineRawSpliceComparison
import all JainFirst.NativeInterface.V2.AffineRawCutsPositive
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
On every positive fibre the open signed margin tests give exactly the
recursively inset affine cut. The deepest corner is the original punctured
component, and the common embedding is the actual affine contraction.
-/

open Complex Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem rawSpliceMargin_iff_actualCut (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (d : ∀ v, Domain (T.arity v)) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ (d v).surface) :
    (T.rawSpliceAccepts hT a (fun w ↦ finiteCoordinate (d w)) r v (outputHalfPlaneCoordinate (d v) z) ∧
      T.rawSpliceMargin a (fun w ↦ finiteCoordinate (d w)) r v (outputHalfPlaneCoordinate (d v) z)) ↔
      z ∈ ((T.withComponentDomains d).singleAffineMarginCutFamily (withComponentDomains_valid hT d) a r hr hr').region v := by
  rw [rawSpliceAccepts_iff_actualCut T hT a d r hr hr' v hz]
  change (_ ∧ _) ↔ z ∈ singleMarginRegion (T.withComponentDomains d) (withComponentDomains_valid hT d) a r hr hr' v
  unfold singleMarginRegion
  rw [mem_inter_iff]
  apply and_congr_right
  intro _
  let P := d (T.parent a)
  let s := T.slot a
  change (if v = T.parent a then
      coordinateInnerRadius (finiteCoordinate P) s r + r * coordinatePadding (finiteCoordinate P) s <
        ‖outputHalfPlaneCoordinate (d v) z - (coordinateCutCenter (finiteCoordinate P) s r : ℂ)‖
      else True) ↔
    z ∈ (if v = T.parent a then {w : ℂ | innerRadiusWithMargin P s r <
      ‖rootOffset P s r ((outputFrame P).toFun w)‖} else univ)
  by_cases hv : v = T.parent a
  · rw [ite_eq_left hv, ite_eq_left hv]
    subst v
    change (coordinateInnerRadius (finiteCoordinate P) s r + r * coordinatePadding (finiteCoordinate P) s <
        ‖outputHalfPlaneCoordinate P z - (coordinateCutCenter (finiteCoordinate P) s r : ℂ)‖) ↔
      innerRadiusWithMargin P s r < ‖rootOffset P s r ((outputFrame P).toFun z)‖
    rw [innerRadiusWithMargin, innerRadius_eq_coordinateInnerRadius, rootOffset, cutCenter_eq_coordinateCutCenter]
    rfl
  · simp only [ite_eq_right hv, mem_univ]

private def positiveMarginStep (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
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
  exact (T.singleAffineMarginCutFamily hT a r hr hr').trans hsub
    (affineBoundedMarginCuts fuel A.contraction.tree A.contraction.valid
      (fun e ↦ p (A.contraction.retained e).val) (fun e ↦ (hp _).le) hL)

private theorem affineBoundedMarginCuts_heq_positiveStep (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel + 1) (hn : 0 < T.edges) :
    HEq (affineBoundedMarginCuts (fuel + 1) T hT p (fun e ↦ (hp e).le) hF)
      (positiveMarginStep fuel T hT p hp hF (lastEdge T hn)) := by
  let S := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
  have hS : S.Nonempty := ⟨lastEdge T hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp _).ne'⟩⟩
  have hall : ¬∀ e, p e = 0 := fun h ↦ (hp (lastEdge T hn)).ne' (h _)
  have h : HEq (affineBoundedMarginCuts (fuel + 1) T hT p (fun e ↦ (hp e).le) hF)
      (positiveMarginStep fuel T hT p hp hF (S.max' hS)) := by
    simp only [affineBoundedMarginCuts, dite_eq_right hall]
    exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
  exact h.trans (dependent_apply_heq (positiveMarginStep fuel T hT p hp hF) (maxPositiveEdge_eq_last hn p hp hS))

set_option maxHeartbeats 3200000 in
private theorem rawCutMargins_positive (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (d : ∀ v, Domain (T.arity v)) (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges = fuel)
    (v : Fin (T.edges + 1)) (z : ℂ) (hz : z ∈ (d v).surface) :
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    let C := affineBoundedMarginCuts fuel U hU p (fun e ↦ (hp e).le) hF.le
    let xs : T.RawFiniteMarks := fun w ↦ finiteCoordinate (d w)
    let q := fun e ↦ oneNodeScale (p e)
    let w := outputHalfPlaneCoordinate (d v) z
    ((rawCutEval fuel T hT xs q v w).accepts ∧ rawCutMargins fuel T hT xs q v w) ↔
      z ∈ C.region v := by
  dsimp only
  induction fuel generalizing T z with
  | zero =>
    have hRegion : (affineBoundedMarginCuts 0 (T.withComponentDomains d) (withComponentDomains_valid hT d) p
        (fun e ↦ (hp e).le) hF.le).region v = (d v).surface := by
      rw [affineBoundedMarginCuts]
      rfl
    rw [hRegion]
    exact ⟨fun _ ↦ hz, fun _ ↦ ⟨trivial, trivial⟩⟩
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
      affineBoundedMarginCuts fuel B.contraction.tree B.contraction.valid p' (fun e ↦ (hp' e).le) hFuel.le
    let C₁ : AffineCutFamily B := U.singleAffineMarginCutFamily hU a r hr hr'
    have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he ↦ ((hp e).ne' he).elim
    let A := affineBounded (fuel + 1) U hU p (fun e ↦ (hp e).le) hF.le
    let C₀ := affineBoundedMarginCuts (fuel + 1) U hU p (fun e ↦ (hp e).le) hF.le
    let Cj : AffineCutFamily (B.trans hsub F) := AffineCutFamily.trans (A₁ := B) (B := F) hsub C₁ C
    have hA : A = B.trans hsub F := affineBounded_positiveStep fuel U hU p hp hF.le hn
    have hC : HEq C₀ Cj := affineBoundedMarginCuts_heq_positiveStep fuel U hU p hp hF.le hn
    have hRegion : C₀.region v = Cj.region v := region_eq_of_heq hA hC v
    let xs : T.RawFiniteMarks := fun w ↦ finiteCoordinate (d w)
    let w₀ := outputHalfPlaneCoordinate (d v) z
    let w := R.vertex v
    let z' := (B.gauge v).toFun z
    let u := T.rawSplicePoint hT a xs r v w₀
    let xs' := T.rawSpliceMarks hT a xs r
    let q' := fun e ↦ oneNodeScale (p' e)
    have hxs : xs' = fun j ↦ finiteCoordinate (d' j) := rawSpliceMarks_eq_finiteCoordinates T hT a d r hr hr₂
    have hPt : u = outputHalfPlaneCoordinate (d' w) z' := by
      dsimp only [u, xs, w₀, d', w, z']
      rw [rawSplicePoint_eq_actualFrame T hT a d r hr hr₂ v hz]
      dsimp only [rawSpliceDomains, B, R, rawCutStencil]
      rfl
    have hTail (hS : z' ∈ (d' w).surface) :
        ((rawCutEval fuel R.tree R.valid xs' q' w u).accepts ∧ rawCutMargins fuel R.tree R.valid xs' q' w u) ↔
          z' ∈ C.region w := by
      rw [hxs, hPt]
      exact ih R.tree R.valid d' p' hp' hFuel w z' hS
    have hHere : (T.rawSpliceAccepts hT a xs r v w₀ ∧ T.rawSpliceMargin a xs r v w₀) ↔ z ∈ C₁.region v :=
      rawSpliceMargin_iff_actualCut T hT a d r hr hr' v hz
    have hDen : T.rawSpliceDenominators hT a xs := rawSpliceDenominators_finiteCoordinates T hT a d
    simp only [rawCutEval, rawCutMargins, dite_eq_left hn]
    change ((T.rawSpliceDenominators hT a xs ∧ T.rawSpliceAccepts hT a xs r v w₀ ∧
        (rawCutEval fuel R.tree R.valid xs' q' w u).accepts) ∧
        (T.rawSpliceMargin a xs r v w₀ ∧ rawCutMargins fuel R.tree R.valid xs' q' w u)) ↔ z ∈ C₀.region v
    rw [hRegion]
    change _ ↔ z ∈ C₁.region v ∧ z' ∈ C.region w
    constructor
    · rintro ⟨⟨_, hCut, hLeft⟩, hInset, hRight⟩
      have h := hHere.mp ⟨hCut, hInset⟩
      exact ⟨h, (hTail (C₁.mapsTo v h)).mp ⟨hLeft, hRight⟩⟩
    · rintro ⟨h, hR⟩
      obtain ⟨hCut, hInset⟩ := hHere.mpr h
      obtain ⟨hLeft, hRight⟩ := (hTail (C₁.mapsTo v h)).mpr hR
      exact ⟨⟨hDen, hCut, hLeft⟩, hInset, hRight⟩

/-- The signed inset region gives exactly the actual closed-disc cut of the
positive contraction at each parameter. -/
theorem rawDiscMarginRegion_positive (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (d : SewingParameters T.edges b → ∀ v, Domain (T.arity v))
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    let U := T.withComponentDomains (d p)
    let hU := withComponentDomains_valid hT (d p)
    {z | (p, z) ∈ T.rawDiscMarginRegion hT d affineSewingScales v} =
      (U.affineMarginCutFamily hU p (fun e ↦ (hp e).le)).region v := by
  let U := T.withComponentDomains (d p)
  let hU := withComponentDomains_valid hT (d p)
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let C := U.affineMarginCutFamily hU p hnn
  dsimp only
  ext z
  constructor
  · rintro ⟨⟨hz, hA, _⟩, hM⟩
    exact (rawCutMargins_positive T.edges T hT (d p) p.1 hp rfl v z hz).mp ⟨hA, hM⟩
  · intro hz
    have hzS : z ∈ (d p v).surface := C.region_subset_surface v hz
    obtain ⟨hA, hM⟩ := (rawCutMargins_positive T.edges T hT (d p) p.1 hp rfl v z hzS).mpr hz
    have hOld : z ∈ (U.affineCutFamily hU p hnn).region v :=
      (rawCutEval_positive_geometry T hT (d p) p hp v z hzS).1.mp hA
    have hReg : (p, z) ∈ T.rawDiscCutRegion hT d affineSewingScales v := by
      change z ∈ {x | (p, x) ∈ T.rawDiscCutRegion hT d affineSewingScales v}
      rwa [rawDiscCutRegion_positive T hT d v p hp]
    exact ⟨hReg, hM⟩

/-- Every punctured component point survives at the deepest corner. -/
theorem rawDiscMarginRegion_nodal {E : Type*}
    (T : DomainTree O) (hT : T.Valid) (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (hp : ∀ e, r p e = 0) :
    {z | (p, z) ∈ T.rawDiscMarginRegion hT d r v} = (d p v).surface := by
  ext z
  constructor
  · exact fun hz ↦ hz.1.1
  · intro hz
    have hReg : (p, z) ∈ T.rawDiscCutRegion hT d r v := by
      change z ∈ {x | (p, x) ∈ T.rawDiscCutRegion hT d r v}
      rwa [rawDiscCutRegion_nodal T hT d r v p hp]
    refine ⟨hReg, ?_⟩
    have hA := hReg.2.1
    unfold rawDiscCutEval at hA
    rw [funext hp] at hA
    change rawCutMargins T.edges T hT (fun w ↦ finiteCoordinate (d p w)) (r p) v
      (outputHalfPlaneCoordinate (d p v) z)
    rw [funext hp]
    exact rawCutMargins_zero_of_accepts T.edges T hT _ v _ hA

/-- Fixed component geometry is the constant-body slice of the signed margin charts. -/
theorem rawDiscMarginRegion_eq_affineMarginCutFamily (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    {z | (p, z) ∈ T.rawDiscMarginRegion hT (fun _ ↦ T.domain) affineSewingScales v} =
      (T.affineMarginCutFamily hT p (fun e ↦ (hp e).le)).region v := by
  rw [rawDiscMarginRegion_positive T hT (fun _ ↦ T.domain) v p hp]
  cases T
  rfl

/-- The actual fixed-component margin cuts are open jointly in the
positive sewing coordinates and points on each source surface. -/
theorem isOpen_affineMarginCutFamily_positiveRegion (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (v : Fin (T.edges + 1)) :
    IsOpen {w : {x : SewingParameters T.edges b × ℂ | x.2 ∈ (T.domain v).surface} |
      ∃ hp : SewingPositive w.val.1, w.val.2 ∈ (T.affineMarginCutFamily hT w.val.1 (fun e ↦ (hp e).le)).region v} := by
  let S := {w : SewingParameters T.edges b × ℂ | w.2 ∈ (T.domain v).surface}
  let R := T.rawDiscMarginRegion hT (fun _ : SewingParameters T.edges b ↦ T.domain) affineSewingScales v
  let P := {w : S | SewingPositive w.val.1}
  have hP : IsOpen P := by
    have heq : P = ⋂ e : Fin T.edges, {w : S | 0 < w.val.1.1 e} := by
      ext w
      simp only [P, SewingPositive, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const
      ((continuous_apply e).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
  have hR : IsOpen {w : S | w.val ∈ R} :=
    isOpen_rawDiscMarginRegion T hT (fun _ ↦ T.domain) affineSewingScales v (fun _ ↦ contDiff_const)
      contDiff_affineSewingScales
  have hEq : {w : S | ∃ hp : SewingPositive w.val.1,
      w.val.2 ∈ (T.affineMarginCutFamily hT w.val.1 (fun e ↦ (hp e).le)).region v} =
      P ∩ {w : S | w.val ∈ R} := by
    ext w
    constructor
    · rintro ⟨hp, hcut⟩
      refine ⟨hp, ?_⟩
      change w.val.2 ∈ {z | (w.val.1, z) ∈ R}
      rwa [rawDiscMarginRegion_eq_affineMarginCutFamily T hT v w.val.1 hp]
    · rintro ⟨hp, hcut⟩
      refine ⟨hp, ?_⟩
      rw [← rawDiscMarginRegion_eq_affineMarginCutFamily T hT v w.val.1 hp]
      exact hcut
  rw [hEq]
  exact hP.inter hR

end JainFirst.NativeInterface.V2.DomainTree
