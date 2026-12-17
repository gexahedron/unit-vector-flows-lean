module

public import JainFirst.Floer.AffineHarmonicEndLimits
public import JainFirst.NativeInterface.V2.AffineNormalizedGaugeAnchors
public import JainFirst.NativeInterface.V2.AffineNormalizedPathEmbed
import all JainFirst.NativeInterface.V2.AffineNormalizedPathEmbed
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.Floer.AffineHarmonicEndLimits
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! The actual affine gauge gives the real-scale readback of all marked points,
before and after normalizing the sewn parent. -/

open Complex Filter Function Metric Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

local notation "cayley" => fun w : ℂ ↦ (w - I) / (w + I)

namespace MarkedAffineSplice

/-- Read back a parent mark whenever the genuine disc gauge realizes the indicated
positive affine map in output frames. -/
theorem affineReadbackMark_eq_pullback {n m : ℕ} (D : Domain n) (d : Domain m)
    (g : DiscAutomorphism) (f : BoundaryAffine)
    (hOut : g.toFun (d.puncture 0) = D.puncture 0)
    (hAffine : ∀ w : ℂ, 0 ≤ w.im →
      (outputFrame D).toFun (g.toFun ((outputFrame d).invFun (cayley w))) =
        cayley ((f.scale : ℂ) * w + (f.offset : ℂ))) (j : Fin (n + 1)) :
    affineReadbackMark D f.scale f.offset j =
      (outputFrame d).toFun (g.invFun (D.puncture j)) := by
  cases j using Fin.cases with
  | zero =>
    rw [affineReadbackMark_zero, ← hOut, g.inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0)),
      outputFrame_output]
  | succ j =>
    let x := (finiteCoordinate D j - f.offset) / f.scale
    let z := (outputFrame d).invFun (realBoundaryPoint x)
    have hC : realBoundaryPoint x ∈ closedDisc :=
      (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (show 0 ≤ (x : ℂ).im by simp)).1
    have hz : z ∈ closedDisc := (outputFrame d).mapsTo_closed_inv hC
    have hp : D.puncture j.succ ∈ closedDisc := sphere_subset_closedBall (D.puncture_mem_discBoundary j.succ)
    have hX : f.scale * x + f.offset = finiteCoordinate D j := by
      dsimp only [x]
      field_simp [f.scale_pos.ne']
      ring
    have hA := hAffine (x : ℂ) (by simp)
    change (outputFrame D).toFun (g.toFun z) = cayley ((f.scale : ℂ) * (x : ℂ) + (f.offset : ℂ)) at hA
    rw [← ofReal_mul, ← ofReal_add, hX, show cayley (finiteCoordinate D j : ℂ) =
      realBoundaryPoint (finiteCoordinate D j) from rfl, ← outputFrame_input D j] at hA
    have hG := (outputFrame D).inverse.1.injOn (g.mapsTo_closed hz) hp hA
    rw [affineReadbackMark_succ, ← hG, g.inverse.1 hz]
    exact ((outputFrame d).inverse.2 hC).symm

end MarkedAffineSplice

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

/-- The actual positive affine map into the raw sewn parent. -/
def affineParentOutputMap {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)
    (v : Fin (T.edges + 1)) : BoundaryAffine :=
  ⟨(T.affinePathCoefficients hT p.1 v).1, T.affinePathScale_pos hT p.1 hp v,
    (T.affinePathCoefficients hT p.1 v).2⟩

/-- The raw affine path coefficients read back even parent marks outside this
component's image region. -/
theorem affineContract_readback_mark {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)
    (v : Fin (T.edges + 1)) :
    let A := T.affineContract hT p (fun e ↦ (hp e).le)
    let D := A.contraction.tree.domain 0
    let f := T.affineParentOutputMap hT p hp v
    ∀ j, affineReadbackMark D f.scale f.offset j =
      (outputFrame (T.domain v)).toFun ((A.gauge v).invFun (D.puncture j)) := by
  let A := T.affineContract hT p (fun e ↦ (hp e).le)
  let D := A.contraction.tree.domain 0
  let f := T.affineParentOutputMap hT p hp v
  have hOut := A.outputPoint_eq v
  rw [affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex v)] at hOut
  exact affineReadbackMark_eq_pullback D (T.domain v) (A.gauge v) f hOut
    (fun _ hw ↦ affinePath_framedGauge T hT p hp v hw)

/-- Compose the raw affine path with the actual root normalization, whose
dilation is read from the assembled root width. -/
def affineNormalizedBodyOutputMap (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) : BoundaryAffine :=
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let k := U.normalizedParentScale hU p.1
  let f := U.affineParentOutputMap hU p hp v
  ⟨k * f.scale, mul_pos (U.normalizedParentScale_pos hU p.1 (fun e ↦ (hp e).le)) f.scale_pos,
    triangleCayleyCoordinate normalizedTriangle 1 + k * (f.offset - U.firstFiniteCoordinate hU 0)⟩

/-- The normalized scale is measured by the actual extremal component anchors. -/
theorem affineNormalizedBodyOutputMap_scale (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    (T.affineNormalizedBodyOutputMap hT v p hp).scale = U.normalizedParentComponentScale hU p hp v := by
  dsimp only
  rw [normalizedParentComponentScale_eq]
  rfl

set_option maxHeartbeats 1800000 in
/-- The normalized gauge has the same affine path formula throughout the
closed upper half-plane, including real points that are source marks. -/
theorem affineNormalizedBodyGauge_framedCayley (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) {w : ℂ} (hw : 0 ≤ w.im) :
    let d := T.bodyDomains hT p.2 v
    let D := (T.affineNormalizedBodyParent hT p).val
    let f := T.affineNormalizedBodyOutputMap hT v p hp
    (outputFrame D).toFun ((T.affineNormalizedBodyGauge hT v p hp).toFun
      ((outputFrame d).invFun (cayley w))) = cayley ((f.scale : ℂ) * w + (f.offset : ℂ)) := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let A := U.affineContract hU p (fun e ↦ (hp e).le)
  let D := T.affineBodyPositiveDomain hT p hp
  let N := stableNormalizedDomain (T.sewnArity_stable hT) D
  let f := U.affineParentOutputMap hU p hp v
  let F := T.affineNormalizedBodyOutputMap hT v p hp
  let z := (outputFrame (d v)).invFun (cayley w)
  let y := (A.gauge v).toFun z
  let W := (f.scale : ℂ) * w + (f.offset : ℂ)
  have hW : 0 ≤ W.im := upperAffine_im_nonneg f.scale_pos.le hw
  have hFr : (outputFrame (A.contraction.tree.domain 0)).toFun y = cayley W :=
    affinePath_framedGauge U hU p hp v hw
  have hD : HEq (A.contraction.tree.domain 0) D :=
    (affineParentDomain_heq U hU p hp).trans (affineBodyPositiveDomain_heq T hT p hp)
  have hAr : A.contraction.tree.arity 0 = T.sewnArity :=
    (affineContract_positive_root_arity U hU p hp).trans (withComponentDomains_sewnArity T d)
  have hEq : ∀ {a b : ℕ} (_ : a = b) (P : Domain a) (Q : Domain b),
      HEq P Q → outputFrame P = outputFrame Q := by
    intro a b h P Q H
    subst b
    rw [eq_of_heq H]
  have hFrD : (outputFrame D).toFun y = cayley W := by rwa [← hEq hAr _ _ hD]
  have hW' : outputHalfPlaneCoordinate D y = W := by
    unfold outputHalfPlaneCoordinate
    rw [hFrD]
    exact inverseCayley_cayley hW
  have hCd : (outputFrame D).toFun y ∈ closedDisc := by
    rw [hFrD]
    exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hW).1
  have hNe : (outputFrame D).toFun y ≠ 1 := by
    rw [hFrD]
    exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hW).2
  have hNorm : N.val.puncture 0 = 1 := by
    unfold PolygonDomain.puncture
    rw [N.property.1, ofReal_zero, zero_mul, exp_zero]
  change (outputFrame (T.affineNormalizedBodyParent hT p).val).toFun
    ((stableNormalizer (T.sewnArity_stable hT) D).toFun y) = cayley ((F.scale : ℂ) * w + (F.offset : ℂ))
  rw [T.affineNormalizedBodyParent_positive hT p hp, outputFrame_toFun_eq]
  change (N.val.puncture 0)⁻¹ * _ = _
  rw [hNorm, inv_one, one_mul, stableNormalizer_eq_normalizeUpperCoordinate_of_framed _ D hCd hNe, hW']
  obtain ⟨hFirst, hWidth⟩ := affineBodyPositiveDomain_anchors T hT p hp
  rw [hFirst, hWidth]
  congr 1
  change normalizeUpperCoordinate (U.firstFiniteCoordinate hU 0) (U.assembledWidth hU p.1 0)
    ((f.scale : ℂ) * w + (f.offset : ℂ)) =
      (((U.normalizedParentScale hU p.1 * f.scale : ℝ) : ℂ) * w +
        ((triangleCayleyCoordinate normalizedTriangle 1 + U.normalizedParentScale hU p.1 *
          (f.offset - U.firstFiniteCoordinate hU 0) : ℝ) : ℂ))
  unfold normalizeUpperCoordinate normalizedParentScale
  push_cast
  ring

/-- Read back all normalized parent marks through the actual normalized moving gauge. -/
theorem affineNormalizedBodyGauge_readback_mark (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)
    (j : Fin (T.sewnArity + 1)) :
    let d := T.bodyDomains hT p.2 v
    let D := (T.affineNormalizedBodyParent hT p).val
    let f := T.affineNormalizedBodyOutputMap hT v p hp
    affineReadbackMark D f.scale f.offset j =
      (outputFrame d).toFun ((T.affineNormalizedBodyGauge hT v p hp).invFun (D.puncture j)) :=
  affineReadbackMark_eq_pullback _ _ _ _ (T.affineNormalizedBodyGauge_output hT v p hp)
    (fun _ hw ↦ T.affineNormalizedBodyGauge_framedCayley hT v p hp hw) j

end DomainTree
end JainFirst.NativeInterface.V2

