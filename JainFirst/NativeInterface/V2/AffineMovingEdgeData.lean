module

public import JainFirst.NativeInterface.V2.AffineMovingWidths
public import JainFirst.NativeInterface.V2.AffineTreePath
public import JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
# Joint affine coordinates with moving component bodies

The gap and child width vary in the actual installed domains. The ratio
of the moving edge dilation to the frozen-body dilation tends to one
even when their common sewing factor vanishes at the limit.
-/

open Filter Function
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_movingInputGap (T : DomainTree O) (d : E → ∀ v, Domain (T.arity v))
    (hd : ∀ v, ContDiff ℝ ∞ (fun x ↦ (d x v).angle)) (e : Fin T.edges) :
    ContDiff ℝ ∞ (fun x ↦ inputGap (d x (T.parent e)) (T.slot e)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  simp only [inputGap_eq_coordinateGap]
  exact contDiffAt_coordinateGap (contDiff_finiteCoordinates (hd (T.parent e))).contDiffAt (T.slot e)

private def affineEdgeWeight (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (e : Fin T.edges) : ℝ :=
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  g / (g + T.assembledWidth hT q e.succ)

private theorem affineEdgeWeight_pos (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (e : Fin T.edges) :
    0 < affineEdgeWeight T hT q e := by
  have hg := inputGap_pos (T.domain (T.parent e)) (T.slot e)
  exact div_pos hg (add_pos_of_pos_of_nonneg hg (assembledWidth_nonneg T hT q hq e.succ))

private theorem edgeDilation_weight (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (e : Fin T.edges) :
    T.edgeDilation hT q e = (2 * oneNodeScale (q e)) * affineEdgeWeight T hT q e := by
  simp only [edgeDilation, affineEdgeWeight, mul_div_assoc]

private theorem contDiffAt_movingEdgeWeight (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (x : E)
    (hd : ∀ v, ContDiff ℝ ∞ (fun s ↦ (d s v).angle))
    (hq : ∀ e, ContDiff ℝ ∞ (fun s ↦ q s e))
    (hx : ∀ v, 0 < T.movingAssembledWidth hT d q v x) (e : Fin T.edges) :
    ContDiffAt ℝ ∞ (fun s ↦ affineEdgeWeight (T.withComponentDomains (d s))
      (withComponentDomains_valid hT (d s)) (q s) e) x := by
  let g (s : E) := inputGap (d s (T.parent e)) (T.slot e)
  have hg : ContDiffAt ℝ ∞ g x := (contDiff_movingInputGap T d hd e).contDiffAt
  have hw := contDiffAt_movingAssembledWidth T hT d q x hd hq hx e.succ
  have hden : g x + T.movingAssembledWidth hT d q e.succ x ≠ 0 :=
    (add_pos (inputGap_pos _ _) (hx e.succ)).ne'
  exact hg.fun_div (hg.add hw) hden

theorem contDiffAt_movingEdgeDilation (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (x : E)
    (hd : ∀ v, ContDiff ℝ ∞ (fun s ↦ (d s v).angle))
    (hq : ∀ e, ContDiff ℝ ∞ (fun s ↦ q s e))
    (hx : ∀ v, 0 < T.movingAssembledWidth hT d q v x) (e : Fin T.edges) :
    ContDiffAt ℝ ∞ (fun s ↦ (T.withComponentDomains (d s)).edgeDilation
      (withComponentDomains_valid hT (d s)) (q s) e) x := by
  simp only [edgeDilation_weight]
  have hr : ContDiffAt ℝ ∞ (fun s ↦ 2 * oneNodeScale (q s e)) x :=
    (contDiff_const.mul (contDiff_oneNodeScale.comp (hq e))).contDiffAt
  exact hr.mul (contDiffAt_movingEdgeWeight T hT d q x hd hq hx e)

theorem contDiffAt_movingPathCoefficients (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (x : E)
    (hd : ∀ v, ContDiff ℝ ∞ (fun s ↦ (d s v).angle))
    (hq : ∀ e, ContDiff ℝ ∞ (fun s ↦ q s e))
    (hx : ∀ v, 0 < T.movingAssembledWidth hT d q v x) (v : Fin (T.edges + 1)) :
    ContDiffAt ℝ ∞ (fun s ↦ (T.withComponentDomains (d s)).affinePathCoefficients
      (withComponentDomains_valid hT (d s)) (q s) v) x := by
  cases hv : v using Fin.cases with
  | zero => simpa only [affinePathCoefficients_zero] using contDiffAt_const (c := ((1, 0) : ℝ × ℝ))
  | succ e =>
    simp only [affinePathCoefficients_succ]
    have h := contDiffAt_movingPathCoefficients T hT d q x hd hq hx (T.parent e)
    have hs := contDiffAt_movingEdgeDilation T hT d q x hd hq hx e
    have ho : ContDiffAt ℝ ∞ (fun s ↦ (T.withComponentDomains (d s)).edgeOffset
        (withComponentDomains_valid hT (d s)) (q s) e) x := by
      let j : Fin (T.arity e.succ) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 e.succ)⟩
      have hP := contDiffAt_pi.mp ((contDiff_finiteCoordinates (hd (T.parent e))).contDiffAt (x := x)) (T.slot e)
      have hC := contDiffAt_pi.mp ((contDiff_finiteCoordinates (hd e.succ)).contDiffAt (x := x)) j
      exact hP.sub (hs.mul hC)
    exact (h.fst.mul hs).prodMk ((h.fst.mul ho).add h.snd)
termination_by v.val
decreasing_by
  have h : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using h

private theorem affineBody_angleFamily_smooth (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) :
    ContDiff ℝ ∞ (fun p : SewingParameters T.edges T.bodyCount ↦ (T.bodyDomains hT p.2 v).angle) :=
  (T.bodyDomains_angle_contDiff hT v).comp contDiff_snd

private theorem sewingCoordinate_smooth (T : DomainTree O) (b : ℕ) (e : Fin T.edges) :
    ContDiff ℝ ∞ (fun p : SewingParameters T.edges b ↦ p.1 e) :=
  (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst

theorem bodyDomains_outputFrame (T : DomainTree O) (hT : T.Valid)
    (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)) :
    outputFrame (T.bodyDomains hT u v) = outputFrame (T.domain v) := by
  have h : (T.bodyDomains hT u v).puncture 0 = (T.domain v).puncture 0 :=
    congrArg (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      (componentBodyChart_angle_anchor (T.domain v) (hT.1 v) _ 0 (Or.inl rfl))
  unfold outputFrame
  congr 2

theorem affineBody_gap_width_tendsto (T : DomainTree O) (hT : T.Valid)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (p : SewingParameters T.edges T.bodyCount)
    (hp : ∀ e, 0 ≤ p.1 e) (hlim : Tendsto seq atTop (𝓝 p))
    (e : Fin T.edges) (v : Fin (T.edges + 1)) :
    let g (q : SewingParameters T.edges T.bodyCount) := inputGap (T.bodyDomains hT q.2 (T.parent e)) (T.slot e)
    let w (q : SewingParameters T.edges T.bodyCount) := T.movingAssembledWidth hT
      (fun r : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT r.2) Prod.fst v q
    Tendsto (g ∘ seq) atTop (𝓝 (g p)) ∧ Tendsto (w ∘ seq) atTop (𝓝 (w p)) ∧
      0 < g p ∧ 0 < w p ∧ ∀ᶠ k in atTop, g p / 2 < g (seq k) ∧ w p / 2 < w (seq k) := by
  let D (r : SewingParameters T.edges T.bodyCount) := T.bodyDomains hT r.2
  let g (r : SewingParameters T.edges T.bodyCount) := inputGap (D r (T.parent e)) (T.slot e)
  let w := T.movingAssembledWidth hT D Prod.fst v
  have hg : 0 < g p := inputGap_pos _ _
  have hw (a : Fin (T.edges + 1)) := movingAssembledWidth_pos T hT D Prod.fst a p hp
  have hG : Tendsto (g ∘ seq) atTop (𝓝 (g p)) :=
    (contDiff_movingInputGap T D (affineBody_angleFamily_smooth T hT) e).continuous.continuousAt.tendsto.comp hlim
  have hW : Tendsto (w ∘ seq) atTop (𝓝 (w p)) :=
    (contDiffAt_movingAssembledWidth T hT D Prod.fst p (affineBody_angleFamily_smooth T hT)
      (sewingCoordinate_smooth T T.bodyCount) hw v).continuousAt.tendsto.comp hlim
  refine ⟨hG,hW,hg,hw v,?_⟩
  exact (hG.eventually (Ioi_mem_nhds (half_lt_self hg))).and
    (hW.eventually (Ioi_mem_nhds (half_lt_self (hw v))))

theorem affineBody_edgeDilation_tendsto (T : DomainTree O) (hT : T.Valid)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (p : SewingParameters T.edges T.bodyCount)
    (hp : ∀ e, 0 ≤ p.1 e) (hlim : Tendsto seq atTop (𝓝 p)) (e : Fin T.edges) :
    let U (q : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT q.2)
    let hU (q : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT q.2)
    Tendsto (fun k ↦ (U (seq k)).edgeDilation (hU (seq k)) (seq k).1 e) atTop
      (𝓝 ((U p).edgeDilation (hU p) p.1 e)) := by
  let D (r : SewingParameters T.edges T.bodyCount) := T.bodyDomains hT r.2
  have H := contDiffAt_movingEdgeDilation T hT D Prod.fst p (affineBody_angleFamily_smooth T hT)
    (sewingCoordinate_smooth T T.bodyCount) (fun v ↦ movingAssembledWidth_pos T hT D Prod.fst v p hp) e
  exact H.continuousAt.tendsto.comp hlim

/-- The sewn edge maps of the moving and frozen bodies have asymptotically
equal dilation even along a retained node where both dilations tend to zero. -/
theorem affineBody_edgeDilation_ratio_tendsto (T : DomainTree O) (hT : T.Valid)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (p : SewingParameters T.edges T.bodyCount)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : ∀ e, 0 ≤ p.1 e)
    (hlim : Tendsto seq atTop (𝓝 p)) (e : Fin T.edges) :
    let U (q : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT q.2)
    let hU (q : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT q.2)
    Tendsto (fun k ↦ (U (seq k)).edgeDilation (hU (seq k)) (seq k).1 e /
      (U p).edgeDilation (hU p) (seq k).1 e) atTop (𝓝 1) := by
  let D (r : SewingParameters T.edges T.bodyCount) := T.bodyDomains hT r.2
  let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (D r)
  let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (D r)
  let W := affineEdgeWeight (U p) (hU p) p.1 e
  have hW : W ≠ 0 := (affineEdgeWeight_pos (U p) (hU p) p.1 hp e).ne'
  have hm : Tendsto (fun k ↦ affineEdgeWeight (U (seq k)) (hU (seq k)) (seq k).1 e) atTop (𝓝 W) := by
    have H := contDiffAt_movingEdgeWeight T hT D Prod.fst p (affineBody_angleFamily_smooth T hT)
      (sewingCoordinate_smooth T T.bodyCount) (fun v ↦ movingAssembledWidth_pos T hT D Prod.fst v p hp) e
    exact H.continuousAt.tendsto.comp hlim
  have hq (f : Fin T.edges) : Tendsto (fun k ↦ (seq k).1 f) atTop (𝓝 (p.1 f)) :=
    (sewingCoordinate_smooth T T.bodyCount f).continuous.continuousAt.tendsto.comp hlim
  have hpw := assembledWidth_tendsto (U p) (hU p) (fun k ↦ (seq k).1) p.1 hp hq e.succ
  have hf : Tendsto (fun k ↦ affineEdgeWeight (U p) (hU p) (seq k).1 e) atTop (𝓝 W) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hpw)
      (add_pos_of_pos_of_nonneg (inputGap_pos _ _) (assembledWidth_nonneg (U p) (hU p) p.1 hp e.succ)).ne'
  have H := hm.div hf hW
  rw [div_self hW] at H
  refine H.congr (fun k ↦ ?_)
  change affineEdgeWeight (U (seq k)) (hU (seq k)) (seq k).1 e / affineEdgeWeight (U p) (hU p) (seq k).1 e =
    (U (seq k)).edgeDilation (hU (seq k)) (seq k).1 e / (U p).edgeDilation (hU p) (seq k).1 e
  have hc : (2 : ℝ) * oneNodeScale ((seq k).1 e) ≠ 0 :=
    (mul_pos (by norm_num) (oneNodeScale_pos (hseq k e))).ne'
  rw [edgeDilation_weight, edgeDilation_weight, mul_div_mul_left _ _ hc]

end JainFirst.NativeInterface.V2.DomainTree

