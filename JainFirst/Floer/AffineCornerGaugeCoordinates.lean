module

public import JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
public import JainFirst.NativeInterface.V2.SingleComponentCompactGeometry
public import JainFirst.NativeInterface.V2.AffineBodyParent
public import JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
public import JainFirst.Floer.AffineHarmonicNormalization
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.AffineHarmonicNormalization

/-! Exact closed-disc affine coordinates for the actual corner gauges. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

theorem outputFrame_ne_one_of_ne_output {m : ℕ} (d : PolygonDomain m) {z : ℂ}
    (hz : z ∈ closedDisc) (h0 : z ≠ d.puncture 0) : (outputFrame d).toFun z ≠ 1 := by
  intro h
  apply h0
  exact (outputFrame d).inverse.1.injOn hz (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))
    (h.trans (outputFrame_output d).symm)

set_option maxHeartbeats 1100000 in
/-- The exact real Cayley action and output match determine the whole affine
coordinate action, including each boundary side of the closed disc. -/
theorem outputHalfPlaneCoordinate_eq_of_realAction {m n : ℕ}
    (d : PolygonDomain m) (p : PolygonDomain n) (g : DiscAutomorphism) (A : BoundaryAffine)
    (hOut : g.toFun (d.puncture 0) = p.puncture 0)
    (hReal : ∀ x : ℝ, (outputFrame p).toFun (g.toFun ((outputFrame d).invFun (realBoundaryPoint x))) =
      realBoundaryPoint (A.apply x))
    {z : ℂ} (hz : z ∈ closedDisc) (h0 : z ≠ d.puncture 0) :
    outputHalfPlaneCoordinate p (g.toFun z) = (A.scale : ℂ) * outputHalfPlaneCoordinate d z + (A.offset : ℂ) := by
  let G := ((outputFrame d).symm.trans g).trans (outputFrame p)
  let marks : Fin 3 → ℂ := ![1,realBoundaryPoint 0,realBoundaryPoint 1]
  have h01 : (1 : ℂ) ≠ realBoundaryPoint 0 := (realBoundaryPoint_ne_one 0).symm
  have h02 : (1 : ℂ) ≠ realBoundaryPoint 1 := (realBoundaryPoint_ne_one 1).symm
  have h12 : realBoundaryPoint 0 ≠ realBoundaryPoint 1 :=
    DomainTree.realBoundaryPoint_injective.ne (by norm_num)
  have hInj : Injective marks := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h01 h).elim
      | exact (h02 h).elim
      | exact (h12 h).elim
      | exact (h01 h.symm).elim
      | exact (h02 h.symm).elim
      | exact (h12 h.symm).elim
  have hDisc (i : Fin 3) : marks i ∈ closedDisc := by
    fin_cases i
    · change (1 : ℂ) ∈ closedDisc
      simp [closedDisc]
    · exact DomainTree.realBoundaryPoint_mem_closed 0
    · exact DomainTree.realBoundaryPoint_mem_closed 1
  have hMatch (i : Fin 3) : G.toFun (marks i) = A.gauge.toFun (marks i) := by
    fin_cases i
    · change (outputFrame p).toFun (g.toFun ((outputFrame d).invFun 1)) = A.gauge.toFun 1
      have h : (outputFrame d).invFun 1 = d.puncture 0 := by
        rw [← outputFrame_output d]
        exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))
      rw [h,hOut,outputFrame_output,A.gauge_one]
    · exact (hReal 0).trans (A.gauge_real 0).symm
    · exact (hReal 1).trans (A.gauge_real 1).symm
  have hEq := discGauge_eqOn_of_three_matches G A.gauge marks hInj hDisc hMatch
  let u := (outputFrame d).toFun z
  let w := outputHalfPlaneCoordinate d z
  have hu : u ∈ closedDisc := (outputFrame d).mapsTo_closed hz
  have hu1 : u ≠ 1 := outputFrame_ne_one_of_ne_output d hz h0
  have hw : 0 ≤ w.im := inverseCayley_im_nonneg hu hu1
  have hW : (w-Complex.I)/(w+Complex.I) = u := cayley_inverseCayley hu1
  have hp := hEq hu
  change (outputFrame p).toFun (g.toFun ((outputFrame d).invFun u)) = A.gauge.toFun u at hp
  rw [(outputFrame d).inverse.1 hz, ← hW] at hp
  change (outputFrame p).toFun (g.toFun z) = A.gauge.toFun (cayley w) at hp
  rw [A.gauge_cayley hw] at hp
  change inverseCayley ((outputFrame p).toFun (g.toFun z)) = _
  rw [hp]
  exact inverseCayley_cayley (DomainTree.upperAffine_im_nonneg A.scale_pos.le hw)

/-- Stable normalization keeps the same affine action throughout the closed
disc away from the output, even through the finite omitted marks. -/
theorem stableNormalizer_outputCoordinate_on_closedDisc {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ closedDisc) (h0 : z ≠ d.puncture 0) :
    let D := (stableNormalizedDomain hn d).val
    let A := stableNormalizationAffine d hn
    outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) =
      (A.scale : ℂ) * outputHalfPlaneCoordinate d z + (A.offset : ℂ) := by
  intro D A
  apply outputHalfPlaneCoordinate_eq_of_realAction d D (stableNormalizer hn d) A
    (stableNormalizer_puncture hn d 0) ?_ hz h0
  intro x
  simpa only [BoundaryAffine.apply,realBoundaryPoint,ofReal_add,ofReal_mul,A,D] using
    stableNormalizer_framedCayley d hn (w := (x : ℂ)) (by simp)

namespace DomainTree

variable {O : Type}

private theorem cornerPathScale_pos (T : DomainTree O) (hT : T.Valid) (r : Fin T.edges → ℝ)
    (hr : ∀ e, 0 < r e) (v : Fin (T.edges + 1)) : 0 < (T.affinePathCoefficients hT r v).1 := by
  cases hv : v using Fin.cases with
  | zero => rw [affinePathCoefficients_zero]; exact one_pos
  | succ e =>
    rw [affinePathCoefficients_succ]
    exact mul_pos (cornerPathScale_pos T hT r hr (T.parent e))
      (edgeDilation_pos T hT r (fun f ↦ (hr f).le) e (hr e))
termination_by v.val
decreasing_by
  have h : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using h

/-- The forward scale and offset of the affine corner gauge are the actual
root-to-fibre path coefficients. -/
def affineBodyCornerForwardAffine (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1)) :
    BoundaryAffine :=
  let A := (T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
    (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp
  let U := T.withComponentDomains (T.bodyDomains hT q.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT q.2)
  let c := U.affinePathCoefficients hU q.1 (A.contraction.origin v)
  ⟨c.1,cornerPathScale_pos U hU q.1 (fun e ↦ hq e) (A.contraction.origin v),c.2⟩

variable (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "d" => (fun p : Param ↦ T.bodyDomains hT (Prod.snd p))
local notation "U" => (fun p : Param ↦ T.withComponentDomains (d p))
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (d p))

variable (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)

local notation "A" => affineContract (U p) (hU p) p hp
local notation "W" => EdgeSetContraction.tree (AffineContraction.contraction A)
local notation "P" => T.affineBodyPositiveDomain hT q hq

variable (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
  (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))


set_option maxHeartbeats 1400000 in
theorem affineBodyCornerGauge_outputCoordinate {z : ℂ} (hz : z ∈ closedDisc) (h0 : z ≠ ((W).domain v).puncture 0) :
    let g := T.affineBodyCornerGauge hT p q hp hq v
    let f := T.affineBodyCornerForwardAffine hT p q hp hq v
    outputHalfPlaneCoordinate P (g.toFun z) =
      (f.scale : ℂ) * outputHalfPlaneCoordinate ((W).domain v) z + (f.offset : ℂ) := by
  intro g f
  apply outputHalfPlaneCoordinate_eq_of_realAction _ _ g f ?_ ?_ hz h0
  · have hout := congrArg g.toFun (T.affineBodyCornerGauge_output hT p q hp hq v)
    rw [g.inverse.2 (sphere_subset_closedBall ((P).puncture_mem_discBoundary 0))] at hout
    exact hout.symm
  · intro x
    dsimp only [g,f,affineBodyCornerForwardAffine,BoundaryAffine.apply]
    exact T.affineBodyCornerGauge_real hT p q hp hq v x

theorem affineBodyCornerForwardAffine_coordinate (i : Fin T.sewnArity) :
    (T.affineBodyCornerForwardAffine hT p q hp hq v).apply
      (T.affineBodyCornerPulledCoordinate hT p q hp hq v i) = finiteCoordinate P i := by
  let E := (U q).affinePathCoefficients (hU q) q.1 ((A).contraction.origin v)
  have he : 0 < E.1 := cornerPathScale_pos (U q) (hU q) q.1 (fun e ↦ hq e) _
  change E.1 * ((finiteCoordinate P i-E.2)/E.1) + E.2 = finiteCoordinate P i
  field_simp [he.ne']
  ring

theorem affineBodyCornerPulledCoordinate_strictMono :
    StrictMono (T.affineBodyCornerPulledCoordinate hT p q hp hq v) := by
  intro i j hij
  let g := T.affineBodyCornerForwardAffine hT p q hp hq v
  have h := coordinate_strictMono P hij
  rw [← T.affineBodyCornerForwardAffine_coordinate hT p q hp hq v i,
    ← T.affineBodyCornerForwardAffine_coordinate hT p q hp hq v j] at h
  exact g.strictMono_apply.lt_iff_lt.mp h

set_option maxHeartbeats 1600000 in
/-- The actual normalized parent corner gauge also has the expected literal
positive affine action on the finite closed-disc coordinates. -/
theorem affineBodyCornerNormalizedGauge_outputCoordinate (hn : 2 ≤ T.sewnArity)
    {z : ℂ} (hz : z ∈ closedDisc) (h0 : z ≠ ((W).domain v).puncture 0) :
    let D := (stableNormalizedDomain hn P).val
    let g := T.affineBodyCornerGauge hT p q hp hq v
    let N := stableNormalizer hn P
    let f := (T.affineBodyCornerForwardAffine hT p q hp hq v).trans (stableNormalizationAffine P hn)
    outputHalfPlaneCoordinate D (N.toFun (g.toFun z)) =
      (f.scale : ℂ) * outputHalfPlaneCoordinate ((W).domain v) z + (f.offset : ℂ) := by
  intro D g N f
  have hNe : g.toFun z ≠ (P).puncture 0 := by
    intro h
    apply h0
    have he := congrArg g.invFun h
    rw [g.inverse.1 hz] at he
    exact he.trans (T.affineBodyCornerGauge_output hT p q hp hq v)
  rw [stableNormalizer_outputCoordinate_on_closedDisc P hn (g.mapsTo_closed hz) hNe,
    T.affineBodyCornerGauge_outputCoordinate hT p q hp hq v hz h0]
  dsimp only [f,BoundaryAffine.trans]
  push_cast
  ring

theorem affineBodyCornerNormalizedForwardAffine_coordinate (hn : 2 ≤ T.sewnArity) (i : Fin T.sewnArity) :
    ((T.affineBodyCornerForwardAffine hT p q hp hq v).trans (stableNormalizationAffine P hn)).apply
      (T.affineBodyCornerPulledCoordinate hT p q hp hq v i) =
        finiteCoordinate (stableNormalizedDomain hn P).val i := by
  rw [BoundaryAffine.trans_apply,T.affineBodyCornerForwardAffine_coordinate hT p q hp hq v i,
    stableNormalizationAffine_finiteCoordinate]
  rfl

end DomainTree

end JainFirst.NativeInterface.V2
