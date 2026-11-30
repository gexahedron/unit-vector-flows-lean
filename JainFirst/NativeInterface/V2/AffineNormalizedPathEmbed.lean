module

public import JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
public import JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.Disc

/-! The signed normalized affine path formula is smooth wherever the widths
and the output Cayley denominator permit it. On positive fibres it gives
the actual gauge at every original source point, independently of cut choice. -/

open Complex Function Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private theorem stableNormalizer_eq_normalizeUpperCoordinate_of_framed
    {n : ℕ} (h : 2 ≤ n) (d : Domain n) {z : ℂ}
    (hDisc : (outputFrame d).toFun z ∈ closedDisc)
    (hNe : (outputFrame d).toFun z ≠ 1) :
    (stableNormalizer h d).toFun z =
      cayley (normalizeUpperCoordinate (finiteCoordinate d ⟨0, by omega⟩)
        (inputWidth d (by omega : 1 ≤ n)) (outputHalfPlaneCoordinate d z)) := by
  let B := frameTriangle h d
  let k := triangleGaugeScale B normalizedTriangle
  let b := triangleGaugeShift B normalizedTriangle
  let w := outputHalfPlaneCoordinate d z
  have hw : 0 ≤ w.im := inverseCayley_im_nonneg hDisc hNe
  have hO : StableExtraction.rotationDisc (B.puncture 0) (norm_puncture B 0) =
      (outputFrame d).symm := rfl
  have hIm : 0 ≤ ((k : ℂ) * w).im := by
    simpa only [mul_im, ofReal_im, ofReal_re, zero_mul, add_zero] using
      mul_nonneg (triangleGaugeScale_pos B normalizedTriangle).le hw
  have hk : k = (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
      inputWidth d (by omega : 1 ≤ n) := by
    dsimp only [k, B, triangleGaugeScale]
    rw [frameFirstCoordinate, frameLastCoordinate]
    rfl
  have hb : b = triangleCayleyCoordinate normalizedTriangle 1 - k * finiteCoordinate d
      (⟨0, by omega⟩ : Fin n) := by
    dsimp only [b, triangleGaugeShift]
    rw [frameFirstCoordinate]
  change (triangleGauge B normalizedTriangle).toFun z = _
  simp only [triangleGauge, DiscAutomorphism.trans, Function.comp_apply]
  rw [hO]
  have hFrame : ((outputFrame d).symm.symm).toFun z = (outputFrame d).toFun z := rfl
  rw [hFrame]
  simp only [StableExtraction.rotationDisc, triangle_puncture_0, one_mul]
  rw [scaleDisc_eq_cayley _ _ hNe]
  change (translateDisc b).toFun (cayley ((k : ℂ) * w)) =
    cayley (normalizeUpperCoordinate (finiteCoordinate d ⟨0, by omega⟩) (inputWidth d (by omega : 1 ≤ n)) w)
  have hTrans : (translateDisc b).toFun (cayley ((k : ℂ) * w)) =
      cayley ((k : ℂ) * w + (b : ℂ)) := translateDisc_cayley b hIm
  rw [hTrans]
  congr 1
  rw [hb, hk, normalizeUpperCoordinate]
  push_cast
  ring

namespace DomainTree

variable {O : Type} {E : Type*}

/-- The source point expressed in the signed root affine coordinates. -/
def rawAffinePathPoint (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (z : ℂ) : ℂ :=
  let U := T.withComponentDomains (d p)
  let A := U.affinePathCoefficients (withComponentDomains_valid hT (d p)) (q p) v
  (A.1 : ℂ) * outputHalfPlaneCoordinate (d p v) z + (A.2 : ℂ)

/-- The signed affine path normalized by the two actual root anchors. -/
def rawNormalizedPathCoordinate (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (z : ℂ) : ℂ :=
  normalizeUpperCoordinate
    ((T.withComponentDomains (d p)).firstFiniteCoordinate (withComponentDomains_valid hT (d p)) 0)
    (T.movingAssembledWidth hT d q 0 p) (T.rawAffinePathPoint hT d q v p z)

/-- The signed embedding, independent of the choice of cut tests. -/
def rawNormalizedPathEmbed (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (z : ℂ) : ℂ :=
  cayley (T.rawNormalizedPathCoordinate hT d q v p z)

theorem rawNormalizedPathCoordinate_im_nonneg (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (p : E) (hp : ∀ e, 0 ≤ q p e)
    {z : ℂ} (hz : z ∈ (d p v).surface) :
    0 ≤ (T.rawNormalizedPathCoordinate hT d q v p z).im := by
  apply normalizeUpperCoordinate_im_nonneg (movingAssembledWidth_pos T hT d q 0 p hp)
  unfold rawAffinePathPoint
  exact upperAffine_im_nonneg
    (affinePathScale_nonneg (T.withComponentDomains (d p)) (withComponentDomains_valid hT (d p)) (q p) hp v)
    (outputHalfPlaneCoordinate_im_nonneg (d p v) hz)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_rawNormalizedPathCoordinate (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle)) (hq : ∀ e, ContDiff ℝ ∞ (fun u ↦ q u e))
    {x : E × ℂ} (hz : x.2 ∈ (d x.1 v).surface)
    (hWidth : ∀ a, 0 < T.movingAssembledWidth hT d q a x.1) :
    ContDiffAt ℝ ∞ (fun y : E × ℂ ↦ T.rawNormalizedPathCoordinate hT d q v y.1 y.2) x := by
  let U (u : E) := T.withComponentDomains (d u)
  let hU (u : E) := withComponentDomains_valid hT (d u)
  let a (u : E) := (U u).firstFiniteCoordinate (hU u) 0
  let W := T.movingAssembledWidth hT d q 0
  let P (u : E) := (U u).affinePathCoefficients (hU u) (q u) v
  let w (y : E × ℂ) := T.rawAffinePathPoint hT d q v y.1 y.2
  have hP : ContDiffAt ℝ ∞ P x.1 :=
    contDiffAt_movingPathCoefficients T hT d q x.1 hd hq hWidth v
  have hPF := hP.comp x contDiff_fst.contDiffAt
  have hθ : ContDiffAt ℝ ∞ (fun y : E × ℂ ↦ (d y.1 v).angle) x := (hd v).contDiffAt.comp x contDiff_fst.contDiffAt
  have hWP := contDiffAt_outputHalfPlaneCoordinate hθ contDiff_snd.contDiffAt hz
  have hPC₁ := ofRealCLM.contDiff.contDiffAt.comp x hPF.fst
  have hPC₂ := ofRealCLM.contDiff.contDiffAt.comp x hPF.snd
  have hw : ContDiffAt ℝ ∞ w x := (hPC₁.mul hWP).add hPC₂
  have hW := contDiffAt_movingAssembledWidth T hT d q x.1 hd hq hWidth 0
  let i : Fin (T.arity 0) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 0)⟩
  have ha : ContDiff ℝ ∞ a := by
    change ContDiff ℝ ∞ (fun u ↦ finiteCoordinate (d u 0) i)
    exact (contDiff_apply ℝ (fun _ : Fin (T.arity 0) ↦ ℝ) i).comp (contDiff_finiteCoordinates (hd 0))
  have hS : ContDiffAt ℝ ∞
      (fun y : E × ℂ ↦ (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1)
        / W y.1) x := contDiffAt_const.fun_div (hW.comp x contDiff_fst.contDiffAt) (hWidth 0).ne'
  have haC : ContDiffAt ℝ ∞ (fun y : E × ℂ ↦ (a y.1 : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (ha.comp contDiff_fst).contDiffAt
  have hsC := ofRealCLM.contDiff.contDiffAt.comp x hS
  exact contDiffAt_const.add (hsC.mul (hw.sub haC))

theorem contDiffAt_rawNormalizedPathEmbed (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (hd : ∀ v, ContDiff ℝ ∞ (fun u ↦ (d u v).angle)) (hq : ∀ e, ContDiff ℝ ∞ (fun u ↦ q u e))
    {x : E × ℂ} (hz : x.2 ∈ (d x.1 v).surface)
    (hWidth : ∀ a, 0 < T.movingAssembledWidth hT d q a x.1)
    (hPole : T.rawNormalizedPathCoordinate hT d q v x.1 x.2 + I ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E × ℂ ↦ T.rawNormalizedPathEmbed hT d q v y.1 y.2) x :=
  (contDiffAt_cayley hPole).comp x
    (contDiffAt_rawNormalizedPathCoordinate T hT d q v hd hq hz hWidth)

end DomainTree

namespace DomainTree

variable {O : Type}

set_option maxHeartbeats 1900000 in
/-- The signed formula is the actual normalized affine gauge throughout
the original positive source surface, so it can serve different cut choices. -/
theorem rawNormalizedPathEmbed_positive (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)
    {z : ℂ} (hz : z ∈ (T.bodyDomains hT p.2 v).surface) :
    T.rawNormalizedPathEmbed hT (fun q ↦ T.bodyDomains hT q.2) Prod.fst v p z =
      (T.affineNormalizedBodyGauge hT v p hp).toFun z := by
  let d (q : SewingParameters T.edges T.bodyCount) := T.bodyDomains hT q.2
  let U := T.withComponentDomains (d p)
  let hU := withComponentDomains_valid hT (d p)
  let A := U.affineContract hU p (fun e ↦ (hp e).le)
  let D := T.affineBodyPositiveDomain hT p hp
  let y := (A.gauge v).toFun z
  let w := T.rawAffinePathPoint hT d Prod.fst v p z
  let x := outputHalfPlaneCoordinate (d p v) z
  have hx := outputHalfPlaneCoordinate_im_nonneg (d p v) hz
  have hzFrame : (outputFrame (d p v)).toFun z ≠ 1 := (outputFrame_on_surface hz).2
  have hC : (outputFrame (d p v)).invFun (cayley x) = z := by
    change (outputFrame (d p v)).invFun (cayley (inverseCayley ((outputFrame (d p v)).toFun z))) = _
    rw [cayley_inverseCayley hzFrame, (outputFrame (d p v)).inverse.1 hz.1]
  have hPt := affinePath_framedGauge U hU p hp v hx
  change (outputFrame (A.contraction.tree.domain 0)).toFun ((A.gauge v).toFun
    ((outputFrame (d p v)).invFun (cayley x))) = cayley w at hPt
  rw [hC] at hPt
  have hD : HEq (A.contraction.tree.domain 0) D :=
    (affineParentDomain_heq U hU p hp).trans (affineBodyPositiveDomain_heq T hT p hp)
  have hAr : A.contraction.tree.arity 0 = T.sewnArity :=
    (affineContract_positive_root_arity U hU p hp).trans (withComponentDomains_sewnArity T (d p))
  have hw : 0 ≤ w.im := upperAffine_im_nonneg
    (affinePathScale_nonneg U hU p.1 (fun e ↦ (hp e).le) v) hx
  have hFrD : (outputFrame D).toFun y = cayley w := by
    have hEq : ∀ {a b : ℕ} (_ : a = b) (P : Domain a) (Q : Domain b),
        HEq P Q → outputFrame P = outputFrame Q := by
      intro a b h P Q H
      subst b
      rw [eq_of_heq H]
    rw [← hEq hAr _ _ hD]
    exact hPt
  have hWD : outputHalfPlaneCoordinate D y = w := by
    unfold outputHalfPlaneCoordinate
    rw [hFrD, inverseCayley_cayley hw]
  obtain ⟨hFirst, hWidth⟩ := affineBodyPositiveDomain_anchors T hT p hp
  have hCd : (outputFrame D).toFun y ∈ closedDisc := by
    rw [hFrD]
    exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  have hNe : (outputFrame D).toFun y ≠ 1 := by
    rw [hFrD]
    exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).2
  change cayley (T.rawNormalizedPathCoordinate hT d Prod.fst v p z) =
    (stableNormalizer (T.sewnArity_stable hT) D).toFun y
  rw [stableNormalizer_eq_normalizeUpperCoordinate_of_framed _ D hCd hNe, hWD]
  change cayley (normalizeUpperCoordinate (U.firstFiniteCoordinate hU 0) (U.assembledWidth hU p.1 0) w) = _
  rw [← hFirst, ← hWidth]

end DomainTree

end JainFirst.NativeInterface.V2
