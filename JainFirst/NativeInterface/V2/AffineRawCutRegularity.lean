module

public import JainFirst.NativeInterface.V2.AffineRawTreeCuts
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.Coherence

/-!
The strict cut tests and denominator tests are open, including at signed
and zero scales. At every accepted point the raw output coordinate is jointly
smooth. The argument permits all component angles to vary.
-/

open Complex Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffAt_transport_marks {m n : ℕ} (h : m = n) {f : E → Fin n → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun u ↦ (congrArg (fun k : ℕ ↦ Fin k → ℝ) h).mpr (f u)) x := by
  cases h
  exact hf

theorem contDiffAt_rawSpliceMarks (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    {xs : E → T.RawFiniteMarks} {r : E → ℝ} {x : E}
    (hx : ∀ v, ContDiffAt ℝ ∞ (fun u ↦ xs u v) x) (hr : ContDiffAt ℝ ∞ r x)
    (hden : T.rawSpliceDenominators hT a (xs x))
    (w : Fin ((T.rawCutStencil hT a).tree.edges + 1)) :
    ContDiffAt ℝ ∞ (fun u ↦ T.rawSpliceMarks hT a (xs u) (r u) w) x := by
  let v := (retainedVertices a w).val
  by_cases h : v = T.parent a
  · have hAr : (T.rawCutStencil hT a).tree.arity w = mergedArity a := ite_eq_left h
    have hg : (fun u ↦ T.rawSpliceMarks hT a (xs u) (r u) w) =
        (fun u ↦ (congrArg (fun n : ℕ ↦ Fin n → ℝ) hAr).mpr
          (coordinateSplice (xs u (T.parent a)) (xs u a.succ) (T.slot a) (childArity_pos hT a) (r u))) := by
      funext u
      unfold rawSpliceMarks
      exact dite_eq_left h
    rw [hg]
    exact contDiffAt_transport_marks hAr (contDiffAt_coordinateSplice (hx _) (hx _) hr _ _ hden.2)
  · have hAr : (T.rawCutStencil hT a).tree.arity w = T.arity v := ite_eq_right h
    have hg : (fun u ↦ T.rawSpliceMarks hT a (xs u) (r u) w) =
        (fun u ↦ (congrArg (fun n : ℕ ↦ Fin n → ℝ) hAr).mpr (xs u v)) := by
      funext u
      unfold rawSpliceMarks
      exact dite_eq_right h
    rw [hg]
    exact contDiffAt_transport_marks hAr (hx v)

theorem contDiffAt_rawSplicePoint (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    {xs : E → T.RawFiniteMarks} {r : E → ℝ} {z : E → ℂ} {x : E}
    (hx : ∀ v, ContDiffAt ℝ ∞ (fun u ↦ xs u v) x) (hr : ContDiffAt ℝ ∞ r x)
    (hz : ContDiffAt ℝ ∞ z x) (hden : T.rawSpliceDenominators hT a (xs x)) (v : Fin (T.edges + 1)) :
    ContDiffAt ℝ ∞ (fun u ↦ T.rawSplicePoint hT a (xs u) (r u) v (z u)) x := by
  by_cases h : v = a.succ
  · simpa only [rawSplicePoint, ite_eq_left h] using
      contDiffAt_coordinateChildPoint (hx (T.parent a)) (hx a.succ) hr hz (T.slot a) (childArity_pos hT a) hden.2
  · simpa only [rawSplicePoint, ite_eq_right h] using hz

private theorem eventually_ne_zero {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] [T1Space Z] [Zero Z]
    {f : P → Z} {x : P} (hf : ContinuousAt f x) (h : f x ≠ 0) : ∀ᶠ u in 𝓝 x, f u ≠ 0 := by
  have S : ({0} : Set Z)ᶜ ∈ 𝓝 (f x) := isClosed_singleton.isOpen_compl.mem_nhds (by simpa using h)
  exact hf.tendsto.eventually S

private theorem eventually_rawSpliceDenominators (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    {xs : E → T.RawFiniteMarks} {x : E} (hx : ∀ v, ContDiffAt ℝ ∞ (fun u ↦ xs u v) x)
    (hA : T.rawSpliceDenominators hT a (xs x)) :
    ∀ᶠ u in 𝓝 x, T.rawSpliceDenominators hT a (xs u) := by
  have hp := contDiffAt_coordinatePreviousGap (hx (T.parent a)) (T.slot a)
  have hg := contDiffAt_coordinateGap (hx (T.parent a)) (T.slot a)
  have hw := contDiffAt_coordinateWidth (hx a.succ) (childArity_pos hT a)
  exact (eventually_ne_zero (hp.add hg).continuousAt hA.1).and
    (eventually_ne_zero (hg.add hw).continuousAt hA.2)

private theorem eventually_rawSpliceAccepts (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    {xs : E → T.RawFiniteMarks} {r : E → ℝ} {z : E → ℂ} {x : E}
    (hx : ∀ v, ContDiffAt ℝ ∞ (fun u ↦ xs u v) x) (hr : ContDiffAt ℝ ∞ r x)
    (hz : ContDiffAt ℝ ∞ z x) (hden : T.rawSpliceDenominators hT a (xs x)) (v : Fin (T.edges + 1))
    (hA : T.rawSpliceAccepts hT a (xs x) (r x) v (z x)) :
    ∀ᶠ u in 𝓝 x, T.rawSpliceAccepts hT a (xs u) (r u) v (z u) := by
  have hC := ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_coordinateCutCenter (hx (T.parent a)) hr (T.slot a))
  by_cases hc : v = a.succ
  · simp only [rawSpliceAccepts, ite_eq_left hc] at hA ⊢
    have hPt := contDiffAt_rawSplicePoint T hT a hx hr hz hden v
    have hR := contDiffAt_coordinateOuterRadius (hx (T.parent a)) hr (T.slot a) hden.1
    exact (hPt.sub hC).continuousAt.norm.tendsto.eventually_lt hR.continuousAt.tendsto hA
  · simp only [rawSpliceAccepts, ite_eq_right hc] at hA ⊢
    by_cases hp : v = T.parent a
    · simp only [ite_eq_left hp] at hA ⊢
      have hR := contDiffAt_coordinateInnerRadius (hx (T.parent a)) hr (T.slot a)
      exact hR.continuousAt.tendsto.eventually_lt (hz.sub hC).continuousAt.norm.tendsto hA
    · simp only [ite_eq_right hp, Filter.eventually_true]

/-- Every accepted raw cut test persists locally, and the actual formula
for its final point is jointly smooth there. -/
theorem rawCutEval_regular (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (xs : E → T.RawFiniteMarks) (r : E → Fin T.edges → ℝ) (z : E → ℂ)
    (x : E) (v : Fin (T.edges + 1))
    (hx : ∀ w, ContDiffAt ℝ ∞ (fun u ↦ xs u w) x)
    (hr : ∀ e, ContDiffAt ℝ ∞ (fun u ↦ r u e) x) (hz : ContDiffAt ℝ ∞ z x)
    (hA : (rawCutEval fuel T hT (xs x) (r x) v (z x)).accepts) :
    ContDiffAt ℝ ∞ (fun u ↦ (rawCutEval fuel T hT (xs u) (r u) v (z u)).point) x ∧
    ∀ᶠ u in 𝓝 x, (rawCutEval fuel T hT (xs u) (r u) v (z u)).accepts := by
  induction fuel generalizing T z with
  | zero => simpa only [rawCutEval, Filter.eventually_true, and_true] using hz
  | succ fuel ih =>
    by_cases hn : 0 < T.edges
    · simp only [rawCutEval, dite_eq_left hn] at hA ⊢
      let a := lastEdge T hn
      let A := T.rawCutStencil hT a
      obtain ⟨hden, hcut, hrest⟩ := hA
      have hy := contDiffAt_rawSplicePoint T hT a hx (hr a) hz hden v
      have h := ih A.tree A.valid
        (fun u ↦ T.rawSpliceMarks hT a (xs u) (r u a))
        (fun u e ↦ r u (A.retained e).val)
        (fun u ↦ T.rawSplicePoint hT a (xs u) (r u a) v (z u)) (A.vertex v)
        (contDiffAt_rawSpliceMarks T hT a hx (hr a) hden) (fun e ↦ hr (A.retained e).val) hy hrest
      refine ⟨h.1, ?_⟩
      exact (eventually_rawSpliceDenominators T hT a hx hden).and
        ((eventually_rawSpliceAccepts T hT a hx (hr a) hz hden v hcut).and h.2)
    · simpa only [rawCutEval, dite_eq_right hn, Filter.eventually_true, and_true] using hz

/-- Evaluate the signed cuts of a moving disc component in its actual
output frame, using the fixed labelled tree for the order and incidence. -/
def rawDiscCutEval (T : DomainTree O) (hT : T.Valid) (d : E → ∀ v, Domain (T.arity v))
    (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1)) (u : E) (z : ℂ) : RawCutEvaluation :=
  rawCutEval T.edges T hT (fun w ↦ finiteCoordinate (d u w)) (r u) v (outputHalfPlaneCoordinate (d u v) z)

/-- The signed cut region as a set of pairs of parameters and source points. -/
def rawDiscCutRegion (T : DomainTree O) (hT : T.Valid) (d : E → ∀ v, Domain (T.arity v))
    (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1)) : Set (E × ℂ) :=
  {w | w.2 ∈ (d w.1 v).surface ∧ (T.rawDiscCutEval hT d r v w.1 w.2).accepts ∧
    (T.rawDiscCutEval hT d r v w.1 w.2).point + I ≠ 0}

/-- The resulting map to the common sewn output frame. -/
def rawDiscCutEmbed (T : DomainTree O) (hT : T.Valid) (d : E → ∀ v, Domain (T.arity v))
    (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1)) (u : E) (z : ℂ) : ℂ :=
  if T.edges = 0 then z else cayley (T.rawDiscCutEval hT d r v u z).point

set_option maxHeartbeats 1200000 in
private theorem rawDiscCutEval_regular (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle))
    (hr : ∀ e, ContDiff ℝ ∞ (fun u ↦ r u e))
    {x : E × ℂ} (hx : x.2 ∈ (d x.1 v).surface) (hA : (T.rawDiscCutEval hT d r v x.1 x.2).accepts) :
    ContDiffAt ℝ ∞ (fun w : E × ℂ ↦ (T.rawDiscCutEval hT d r v w.1 w.2).point) x ∧
    ∀ᶠ w in 𝓝 x, (T.rawDiscCutEval hT d r v w.1 w.2).accepts := by
  let xs (w : E × ℂ) : T.RawFiniteMarks := fun u ↦ finiteCoordinate (d w.1 u)
  let q (w : E × ℂ) : Fin T.edges → ℝ := r w.1
  let z (w : E × ℂ) : ℂ := outputHalfPlaneCoordinate (d w.1 v) w.2
  have hxs (u : Fin (T.edges + 1)) : ContDiffAt ℝ ∞ (fun w ↦ xs w u) x :=
    ((contDiff_finiteCoordinates (hd u)).comp contDiff_fst).contDiffAt
  have hq (e : Fin T.edges) : ContDiffAt ℝ ∞ (fun w ↦ q w e) x :=
    ((hr e).comp contDiff_fst).contDiffAt
  have hdv : ContDiffAt ℝ ∞ (fun w : E × ℂ ↦ (d w.1 v).angle) x :=
    ((hd v).comp contDiff_fst).contDiffAt
  have hz : ContDiffAt ℝ ∞ z x :=
    contDiffAt_outputHalfPlaneCoordinate (d := fun w : E × ℂ ↦ d w.1 v) hdv contDiff_snd.contDiffAt hx
  change (rawCutEval T.edges T hT (xs x) (q x) v (z x)).accepts at hA
  change ContDiffAt ℝ ∞ (fun w ↦ (rawCutEval T.edges T hT (xs w) (q w) v (z w)).point) x ∧
    ∀ᶠ w in 𝓝 x, (rawCutEval T.edges T hT (xs w) (q w) v (z w)).accepts
  exact rawCutEval_regular T.edges T hT xs q z x v hxs hq hz hA

/-- Joint openness in the signed parameters and the point on the moving
punctured component. -/
theorem isOpen_rawDiscCutRegion (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle))
    (hr : ∀ e, ContDiff ℝ ∞ (fun u ↦ r u e)) :
    IsOpen {w : {w : E × ℂ | w.2 ∈ (d w.1 v).surface} | w.val ∈ T.rawDiscCutRegion hT d r v} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨hS, hA, hDen⟩ := hx
  have h := rawDiscCutEval_regular T hT d r v hd hr hS hA
  have hPole := eventually_ne_zero (h.1.add contDiffAt_const).continuousAt hDen
  have hcont := (continuous_subtype_val.continuousAt (x := x)).tendsto
  filter_upwards [hcont.eventually h.2, hcont.eventually hPole] with w hw hne
  exact ⟨w.property, hw, hne⟩

/-- Joint smoothness of the signed embedding on the actual open cut region. -/
theorem contDiffOn_rawDiscCutEmbed (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle))
    (hr : ∀ e, ContDiff ℝ ∞ (fun u ↦ r u e)) :
    ContDiffOn ℝ ∞ (fun w : E × ℂ ↦ T.rawDiscCutEmbed hT d r v w.1 w.2) (T.rawDiscCutRegion hT d r v) := by
  intro x hx
  obtain ⟨hS, hA, hDen⟩ := hx
  by_cases hzero : T.edges = 0
  · simp only [rawDiscCutEmbed, ite_eq_left hzero]
    exact contDiff_snd.contDiffAt.contDiffWithinAt
  · have h := rawDiscCutEval_regular T hT d r v hd hr hS hA
    simpa only [rawDiscCutEmbed, ite_eq_right hzero, Function.comp_def] using
      ((contDiffAt_cayley hDen).comp x h.1).contDiffWithinAt

end JainFirst.NativeInterface.V2.DomainTree
