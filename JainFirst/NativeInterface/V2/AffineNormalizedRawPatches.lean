module

public import JainFirst.NativeInterface.V2.AffineRawMarginPositive
public import JainFirst.NativeInterface.V2.AffineMovingWidths
public import JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineRawMarginPositive
import all JainFirst.NativeInterface.V2.AffineRawMarginRegularity
import all JainFirst.NativeInterface.V2.AffineRawCutRegularity
import all JainFirst.NativeInterface.V2.AffineRawCutsNodal
import all JainFirst.NativeInterface.V2.AffineRawCutsPositive
import all JainFirst.NativeInterface.V2.AffineSignedRegionGeometry
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
Normalize the signed moving component maps by the actual parent's
extremal finite coordinates. The extra denominator guards are open,
retain the whole nodal fibre and preserve every positive margin cut.
-/

open Complex Filter Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {E : Type*}

/-- The common parent point in the normalized half-plane coordinate,
evaluated by the signed affine formulas. -/
def rawNormalizedCoordinate (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (z : ℂ) : ℂ :=
  normalizeUpperCoordinate
    ((T.withComponentDomains (d p)).firstFiniteCoordinate (withComponentDomains_valid hT (d p)) 0)
    (T.movingAssembledWidth hT d q 0 p)
    (T.rawDiscCutEval hT d (fun u e ↦ oneNodeScale (q u e)) v p z).point

/-- Signed margin charts in the normalized parent frame. -/
def rawNormalizedMarginRegion (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) : Set (E × ℂ) :=
  T.rawDiscMarginRegion hT d (fun u e ↦ oneNodeScale (q u e)) v ∩
    {w | (∀ a, 0 < T.movingAssembledWidth hT d q a w.1) ∧ T.rawNormalizedCoordinate hT d q v w.1 w.2 + I ≠ 0}

/-- Signed disc-valued formula for the actual normalized embedding on its
positive cut, with an open smooth continuation through zero. -/
def rawNormalizedMarginEmbed (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (z : ℂ) : ℂ :=
  cayley (T.rawNormalizedCoordinate hT d q v p z)

private theorem rawDiscCutEval_nodal_im (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (hp : ∀ e, q p e = 0) {z : ℂ} (hz : z ∈ (d p v).surface) :
    0 ≤ (T.rawDiscCutEval hT d (fun u e ↦ oneNodeScale (q u e)) v p z).point.im := by
  let xs : T.RawFiniteMarks := fun w ↦ finiteCoordinate (d p w)
  let w := outputHalfPlaneCoordinate (d p v) z
  have hs : T.RawMarksSeparated xs :=
    ⟨fun j ↦ (coordinate_strictMono (d p j)).monotone,
      fun e _ h ↦ (coordinate_strictMono (d p (T.parent e))).injective h⟩
  have hw : T.RawPointAway xs v w := by
    intro e he
    subst v
    exact outputHalfPlaneCoordinate_ne_mark (d p (T.parent e)) hz (T.slot e)
  have hIm : 0 ≤ w.im := outputHalfPlaneCoordinate_im_nonneg (d p v) hz
  have h := (rawCutEval_zero T.edges T hT xs hs v w hw hIm).2
  change 0 ≤ (rawCutEval T.edges T hT xs (fun e ↦ oneNodeScale (q p e)) v w).point.im
  rw [show (fun e ↦ oneNodeScale (q p e)) = (fun _ ↦ 0) by
    funext e
    rw [hp e, oneNodeScale_zero]]
  exact h

/-- At the deepest corner every punctured moving source point belongs to
the signed normalized region. -/
theorem rawNormalizedMarginRegion_nodal (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (p : E) (hp : ∀ e, q p e = 0) :
    {z | (p, z) ∈ T.rawNormalizedMarginRegion hT d q v} = (d p v).surface := by
  ext z
  constructor
  · exact fun hz ↦ hz.1.1.1
  · intro hz
    have hReg : (p, z) ∈ T.rawDiscMarginRegion hT d (fun u e ↦ oneNodeScale (q u e)) v := by
      change z ∈ {w | (p, w) ∈ T.rawDiscMarginRegion hT d (fun u e ↦ oneNodeScale (q u e)) v}
      rw [rawDiscMarginRegion_nodal T hT d _ v p (fun e ↦ (congrArg oneNodeScale (hp e)).trans oneNodeScale_zero)]
      exact hz
    have hWidths (w : Fin (T.edges + 1)) : 0 < T.movingAssembledWidth hT d q w p :=
      movingAssembledWidth_pos T hT d q w p (fun e ↦ (hp e).ge)
    exact ⟨hReg, hWidths, add_I_ne_zero_of_im_nonneg
      (normalizeUpperCoordinate_im_nonneg (hWidths 0) (rawDiscCutEval_nodal_im T hT d q v p hp hz))⟩

/-- The positive regions are precisely the actual recursively inset cuts
with the installed moving domains. -/
theorem rawNormalizedMarginRegion_positive (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (d : SewingParameters T.edges b → ∀ v, Domain (T.arity v))
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    let U := T.withComponentDomains (d p)
    let hU := withComponentDomains_valid hT (d p)
    {z | (p, z) ∈ T.rawNormalizedMarginRegion hT d Prod.fst v} =
      (U.affineMarginCutFamily hU p (fun e ↦ (hp e).le)).region v := by
  let U := T.withComponentDomains (d p)
  let hU := withComponentDomains_valid hT (d p)
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := U.affineContract hU p hnn
  let C := U.affineMarginCutFamily hU p hnn
  let R := T.rawDiscMarginRegion hT d affineSewingScales v
  have hR := rawDiscMarginRegion_positive T hT d v p hp
  dsimp only at hR ⊢
  rw [← hR]
  ext z
  constructor
  · exact fun hz ↦ hz.1
  · intro hz
    have hzF : z ∈ C.region v := Set.ext_iff.mp hR z |>.mp hz
    have hzS : z ∈ (d p v).surface := C.region_subset_surface v hzF
    have hWidths (w : Fin (T.edges + 1)) : 0 < T.movingAssembledWidth hT d Prod.fst w p :=
      movingAssembledWidth_pos T hT d Prod.fst w p hnn
    have hA := (rawCutEval_positive_geometry T hT (d p) p hp v z hzS).2 hz.1.2.1
    let e := A.contraction.tree.domain (A.contraction.vertex v)
    have hIm := outputHalfPlaneCoordinate_im_nonneg e (C.mapsTo v hzF)
    change (T.rawDiscCutEval hT d affineSewingScales v p z).point =
      outputHalfPlaneCoordinate e ((A.gauge v).toFun z) at hA
    have hRawIm : 0 ≤ (T.rawDiscCutEval hT d affineSewingScales v p z).point.im := hA.symm ▸ hIm
    exact ⟨hz, hWidths, add_I_ne_zero_of_im_nonneg (normalizeUpperCoordinate_im_nonneg (hWidths 0) hRawIm)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2200000 in
private theorem contDiffAt_rawNormalizedCoordinate (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle)) (hq : ∀ e, ContDiff ℝ ∞ (fun u ↦ q u e))
    {x : E × ℂ} (hx : x ∈ T.rawNormalizedMarginRegion hT d q v) :
    ContDiffAt ℝ ∞ (fun y : E × ℂ ↦ T.rawNormalizedCoordinate hT d q v y.1 y.2) x := by
  let a (u : E) := ((T.withComponentDomains (d u)).firstFiniteCoordinate (withComponentDomains_valid hT (d u)) 0)
  let W := T.movingAssembledWidth hT d q 0
  let q' (u : E) (e : Fin T.edges) := oneNodeScale (q u e)
  let w (y : E × ℂ) := (T.rawDiscCutEval hT d q' v y.1 y.2).point
  have hE := rawDiscCutEval_regular T hT d q' v hd (fun e ↦ contDiff_oneNodeScale.comp (hq e)) hx.1.1.1 hx.1.1.2.1
  have hw : ContDiffAt ℝ ∞ w x := hE.1
  have hW := contDiffAt_movingAssembledWidth T hT d q x.1 hd hq hx.2.1 0
  let i : Fin (T.arity 0) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 0)⟩
  have ha : ContDiff ℝ ∞ a := by
    change ContDiff ℝ ∞ (fun u ↦ finiteCoordinate (d u 0) i)
    exact (contDiff_apply ℝ (fun _ : Fin (T.arity 0) ↦ ℝ) i).comp (contDiff_finiteCoordinates (hd 0))
  have hS : ContDiffAt ℝ ∞
      (fun y : E × ℂ ↦ (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1)
        / W y.1) x := contDiffAt_const.fun_div (hW.comp x contDiff_fst.contDiffAt) (hx.2.1 0).ne'
  have haC : ContDiffAt ℝ ∞ (fun y : E × ℂ ↦ (a y.1 : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (ha.comp contDiff_fst).contDiffAt
  have hsC := ofRealCLM.contDiff.contDiffAt.comp x hS
  exact contDiffAt_const.add (hsC.mul (hw.sub haC))

/-- Relative openness holds on the full moving punctured surface,
including through signed sewing coordinates. -/
theorem isOpen_rawNormalizedMarginRegion (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle)) (hq : ∀ e, ContDiff ℝ ∞ (fun u ↦ q u e)) :
    IsOpen {w : {w : E × ℂ | w.2 ∈ (d w.1 v).surface} | w.val ∈ T.rawNormalizedMarginRegion hT d q v} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hR := isOpen_rawDiscMarginRegion T hT d (fun u e ↦ oneNodeScale (q u e)) v hd
    (fun e ↦ contDiff_oneNodeScale.comp (hq e))
  have hW := isOpen_movingAssembledWidth_positive T hT d q hd hq
  have hPole := eventually_ne_zero
    ((contDiffAt_rawNormalizedCoordinate T hT d q v hd hq (x := x.val) hx).add contDiffAt_const).continuousAt hx.2.2
  have hVal := (continuous_subtype_val.continuousAt (x := x)).tendsto
  have hFst := ((continuous_fst.comp continuous_subtype_val).continuousAt (x := x)).tendsto
  filter_upwards [hR.mem_nhds (x := x) hx.1, hFst.eventually (hW.mem_nhds hx.2.1), hVal.eventually hPole] with w hw hWidth hNe
  exact ⟨hw, hWidth, hNe⟩

/-- The normalized embedding is jointly smooth on this signed total region. -/
theorem contDiffOn_rawNormalizedMarginEmbed (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle)) (hq : ∀ e, ContDiff ℝ ∞ (fun u ↦ q u e)) :
    ContDiffOn ℝ ∞ (fun w : E × ℂ ↦ T.rawNormalizedMarginEmbed hT d q v w.1 w.2)
      (T.rawNormalizedMarginRegion hT d q v) := by
  intro x hx
  exact ((contDiffAt_cayley hx.2.2).comp x (contDiffAt_rawNormalizedCoordinate T hT d q v hd hq hx)).contDiffWithinAt

end JainFirst.NativeInterface.V2.DomainTree
