module

public import JainFirst.NativeInterface.V2.AffineRawCutRegularity
import all JainFirst.NativeInterface.V2.AffineRawCutRegularity
import all JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.Coherence

/-!
Record the extra strict margins along the same signed recurrence as the
raw embeddings. Their tests are open on the signed cut region and disappear
at the deepest corner. The affine point formulas are unchanged.
-/

open Complex Filter Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- The additional parent test for an inset inner cut. -/
def rawSpliceMargin (T : DomainTree O) (a : Fin T.edges) (xs : T.RawFiniteMarks)
    (r : ℝ) (v : Fin (T.edges + 1)) (z : ℂ) : Prop :=
  let p := xs (T.parent a)
  let s := T.slot a
  if v = T.parent a then coordinateInnerRadius p s r + r * coordinatePadding p s <
    ‖z - (coordinateCutCenter p s r : ℂ)‖ else True

/-- The inset parent tests at all stages visited by the original source point. -/
def rawCutMargins : (fuel : ℕ) → (T : DomainTree O) → (hT : T.Valid) → T.RawFiniteMarks →
    (Fin T.edges → ℝ) → Fin (T.edges + 1) → ℂ → Prop
  | 0, _, _, _, _, _, _ => True
  | fuel + 1, T, hT, xs, q, v, z =>
    if h : 0 < T.edges then
      let a := lastEdge T h
      let A := T.rawCutStencil hT a
      T.rawSpliceMargin a xs (q a) v z ∧
        rawCutMargins fuel A.tree A.valid (T.rawSpliceMarks hT a xs (q a))
          (fun e ↦ q (A.retained e).val) (A.vertex v) (T.rawSplicePoint hT a xs (q a) v z)
    else True

theorem rawCutMargins_zero_of_accepts (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (xs : T.RawFiniteMarks) (v : Fin (T.edges + 1)) (z : ℂ)
    (hA : (rawCutEval fuel T hT xs (fun _ ↦ 0) v z).accepts) :
    rawCutMargins fuel T hT xs (fun _ ↦ 0) v z := by
  induction fuel generalizing T z with
  | zero => trivial
  | succ fuel ih =>
    by_cases hn : 0 < T.edges
    · simp only [rawCutMargins, rawCutEval, dite_eq_left hn] at hA ⊢
      refine ⟨?_, ih _ _ _ _ _ hA.2.2⟩
      let a := lastEdge T hn
      have hCut : T.rawSpliceAccepts hT a xs 0 v z := hA.2.1
      change T.rawSpliceMargin a xs 0 v z
      by_cases hv : v = T.parent a
      · have hC : v ≠ a.succ := fun h ↦ (hT.2.1 a).ne (hv.symm.trans h)
        simpa only [rawSpliceMargin, rawSpliceAccepts, ite_eq_right hC, ite_eq_left hv, zero_mul, add_zero] using hCut
      · simp only [rawSpliceMargin, ite_eq_right hv]
    · simp only [rawCutMargins, dite_eq_right hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eventually_rawSpliceMargin (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    {xs : E → T.RawFiniteMarks} {r : E → ℝ} {z : E → ℂ} {x : E}
    (hx : ∀ v, ContDiffAt ℝ ∞ (fun u ↦ xs u v) x) (hr : ContDiffAt ℝ ∞ r x)
    (hz : ContDiffAt ℝ ∞ z x) (hden : T.rawSpliceDenominators hT a (xs x)) (v : Fin (T.edges + 1))
    (hA : T.rawSpliceMargin a (xs x) (r x) v (z x)) :
    ∀ᶠ u in 𝓝 x, T.rawSpliceMargin a (xs u) (r u) v (z u) := by
  by_cases hp : v = T.parent a
  · simp only [rawSpliceMargin, ite_eq_left hp] at hA ⊢
    have hC := ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_coordinateCutCenter (hx (T.parent a)) hr (T.slot a))
    have hR := (contDiffAt_coordinateInnerRadius (hx (T.parent a)) hr (T.slot a)).add
      (hr.mul (contDiffAt_coordinatePadding (hx (T.parent a)) (T.slot a) hden.1))
    exact hR.continuousAt.tendsto.eventually_lt (hz.sub hC).continuousAt.norm.tendsto hA
  · simp only [rawSpliceMargin, ite_eq_right hp, Filter.eventually_true]

/-- The added strict insets persist on a neighborhood of each accepted point. -/
theorem rawCutMargins_eventually (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (xs : E → T.RawFiniteMarks) (r : E → Fin T.edges → ℝ) (z : E → ℂ)
    (x : E) (v : Fin (T.edges + 1))
    (hx : ∀ w, ContDiffAt ℝ ∞ (fun u ↦ xs u w) x)
    (hr : ∀ e, ContDiffAt ℝ ∞ (fun u ↦ r u e) x) (hz : ContDiffAt ℝ ∞ z x)
    (hA : (rawCutEval fuel T hT (xs x) (r x) v (z x)).accepts)
    (hM : rawCutMargins fuel T hT (xs x) (r x) v (z x)) :
    ∀ᶠ u in 𝓝 x, rawCutMargins fuel T hT (xs u) (r u) v (z u) := by
  induction fuel generalizing T z with
  | zero => simp only [rawCutMargins, Filter.eventually_true]
  | succ fuel ih =>
    by_cases hn : 0 < T.edges
    · simp only [rawCutMargins, rawCutEval, dite_eq_left hn] at hA hM ⊢
      let a := lastEdge T hn
      let A := T.rawCutStencil hT a
      have hy := contDiffAt_rawSplicePoint T hT a hx (hr a) hz hA.1 v
      have hTail := ih A.tree A.valid
        (fun u ↦ T.rawSpliceMarks hT a (xs u) (r u a))
        (fun u e ↦ r u (A.retained e).val)
        (fun u ↦ T.rawSplicePoint hT a (xs u) (r u a) v (z u)) (A.vertex v)
        (contDiffAt_rawSpliceMarks T hT a hx (hr a) hA.1) (fun e ↦ hr (A.retained e).val) hy hA.2.2 hM.2
      exact (eventually_rawSpliceMargin T hT a hx (hr a) hz hA.1 v hM.1).and hTail
    · simp only [rawCutMargins, dite_eq_right hn, Filter.eventually_true]

/-- The signed and moving cuts with inset parent circles. -/
def rawDiscMarginRegion (T : DomainTree O) (hT : T.Valid) (d : E → ∀ v, Domain (T.arity v))
    (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1)) : Set (E × ℂ) :=
  T.rawDiscCutRegion hT d r v ∩ {w |
    rawCutMargins T.edges T hT (fun u ↦ finiteCoordinate (d w.1 u)) (r w.1) v
      (outputHalfPlaneCoordinate (d w.1 v) w.2)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem rawDiscMarginRegion_subset (T : DomainTree O) (hT : T.Valid) (d : E → ∀ v, Domain (T.arity v))
    (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1)) :
    T.rawDiscMarginRegion hT d r v ⊆ T.rawDiscCutRegion hT d r v := inter_subset_left

/-- Openness on the total moving surface holds through zero and signed parameters. -/
theorem isOpen_rawDiscMarginRegion (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle)) (hr : ∀ e, ContDiff ℝ ∞ (fun u ↦ r u e)) :
    IsOpen {w : {w : E × ℂ | w.2 ∈ (d w.1 v).surface} | w.val ∈ T.rawDiscMarginRegion hT d r v} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxR := hx.1
  have hOpen := isOpen_rawDiscCutRegion T hT d r v hd hr
  have hReg := hOpen.mem_nhds (x := x) hxR
  let xs (w : E × ℂ) : T.RawFiniteMarks := fun u ↦ finiteCoordinate (d w.1 u)
  let q (w : E × ℂ) : Fin T.edges → ℝ := r w.1
  let z (w : E × ℂ) : ℂ := outputHalfPlaneCoordinate (d w.1 v) w.2
  have hxs (u : Fin (T.edges + 1)) : ContDiffAt ℝ ∞ (fun w ↦ xs w u) x.val :=
    ((contDiff_finiteCoordinates (hd u)).comp contDiff_fst).contDiffAt
  have hq (e : Fin T.edges) : ContDiffAt ℝ ∞ (fun w ↦ q w e) x.val :=
    ((hr e).comp contDiff_fst).contDiffAt
  have hdv : ContDiffAt ℝ ∞ (fun w : E × ℂ ↦ (d w.1 v).angle) x.val :=
    ((hd v).comp contDiff_fst).contDiffAt
  have hz : ContDiffAt ℝ ∞ z x.val := contDiffAt_outputHalfPlaneCoordinate
    (d := fun w : E × ℂ ↦ d w.1 v) hdv contDiff_snd.contDiffAt hxR.1
  have hM := rawCutMargins_eventually T.edges T hT xs q z x.val v hxs hq hz hxR.2.1 hx.2
  have hcont := (continuous_subtype_val.continuousAt (x := x)).tendsto
  filter_upwards [hReg, hcont.eventually hM] with w hw hmw
  exact ⟨hw, hmw⟩

/-- The signed gauge remains jointly smooth on the inset region. -/
theorem contDiffOn_rawDiscMarginEmbed (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle)) (hr : ∀ e, ContDiff ℝ ∞ (fun u ↦ r u e)) :
    ContDiffOn ℝ ∞ (fun w : E × ℂ ↦ T.rawDiscCutEmbed hT d r v w.1 w.2) (T.rawDiscMarginRegion hT d r v) :=
  (contDiffOn_rawDiscCutEmbed T hT d r v hd hr).mono (rawDiscMarginRegion_subset T hT d r v)

end JainFirst.NativeInterface.V2.DomainTree
