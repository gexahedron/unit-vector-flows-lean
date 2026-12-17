module

public import JainFirst.NativeInterface.V2.AffineRawTreeCuts
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
public import JainFirst.NativeInterface.V2.AffineTreeCuts
public import JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
On a genuine positive one-edge splice, the raw lists and the point map
are exactly the finite coordinates of the actual joined domains. The
strict tests are the already constructed cut regions.
-/

open Complex Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Actual component domains after moving the bodies and doing this splice.
The fixed stencil supplies the same dependent list of component arities. -/
def rawSpliceDomains (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (d : ∀ v, Domain (T.arity v)) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    ∀ w, Domain ((T.rawCutStencil hT a).tree.arity w) :=
  (singleAffineContraction (T.withComponentDomains d) (withComponentDomains_valid hT d) a r hr hr').contraction.tree.domain

theorem rawSpliceDomains_tree (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (d : ∀ v, Domain (T.arity v)) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (singleAffineContraction (T.withComponentDomains d) (withComponentDomains_valid hT d) a r hr hr').contraction.tree =
      ((T.rawCutStencil hT a).tree).withComponentDomains (T.rawSpliceDomains hT a d r hr hr') := by
  unfold rawCutStencil rawSpliceDomains withComponentDomains
  rfl

private theorem finiteCoordinate_cast {m n : ℕ} (h : m = n) (d : Domain n) :
    finiteCoordinate ((congrArg Domain h).mpr d) =
      (congrArg (fun k : ℕ ↦ Fin k → ℝ) h).mpr (finiteCoordinate d) := by
  cases h
  rfl

theorem rawSpliceMarks_eq_finiteCoordinates (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (d : ∀ v, Domain (T.arity v)) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    T.rawSpliceMarks hT a (fun w ↦ finiteCoordinate (d w)) r =
      fun w ↦ finiteCoordinate (T.rawSpliceDomains hT a d r hr hr' w) := by
  funext w
  let u := (retainedVertices a w).val
  let D := mergedDomain (d (T.parent a)) (d a.succ) (T.slot a) (childArity_pos hT a) r hr hr'
  by_cases hu : u = T.parent a
  · have hAr : (T.rawCutStencil hT a).tree.arity w = mergedArity a := ite_eq_left hu
    have hD : T.rawSpliceDomains hT a d r hr hr' w = (congrArg Domain hAr).mpr D := by
      change contractedDomain (T := T.withComponentDomains d) a D w = _
      unfold contractedDomain
      exact dite_eq_left hu
    have hRaw : T.rawSpliceMarks hT a (fun w ↦ finiteCoordinate (d w)) r w =
        (congrArg (fun k : ℕ ↦ Fin k → ℝ) hAr).mpr
          (coordinateSplice (finiteCoordinate (d (T.parent a))) (finiteCoordinate (d a.succ))
            (T.slot a) (childArity_pos hT a) r) := by
      unfold rawSpliceMarks
      exact dite_eq_left hu
    rw [hRaw, hD, finiteCoordinate_cast hAr]
    dsimp only [D]
    rw [finiteCoordinate_mergedDomain_eq_coordinateSplice]
  · have hAr : (T.rawCutStencil hT a).tree.arity w = T.arity u := ite_eq_right hu
    have hD : T.rawSpliceDomains hT a d r hr hr' w = (congrArg Domain hAr).mpr (d u) := by
      change contractedDomain (T := T.withComponentDomains d) a D w = _
      unfold contractedDomain
      exact dite_eq_right hu
    have hRaw : T.rawSpliceMarks hT a (fun w ↦ finiteCoordinate (d w)) r w =
        (congrArg (fun k : ℕ ↦ Fin k → ℝ) hAr).mpr (finiteCoordinate (d u)) := by
      unfold rawSpliceMarks
      exact dite_eq_right hu
    rw [hRaw, hD, finiteCoordinate_cast hAr]

theorem rawSpliceDenominators_finiteCoordinates (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (d : ∀ v, Domain (T.arity v)) : T.rawSpliceDenominators hT a (fun w ↦ finiteCoordinate (d w)) := by
  have hp := previousGap_pos (d (T.parent a)) (T.slot a)
  have hg := inputGap_pos (d (T.parent a)) (T.slot a)
  have hw := inputWidth_nonneg (d a.succ) (childArity_pos hT a)
  dsimp only [rawSpliceDenominators]
  rw [← previousGap_eq_coordinatePreviousGap, ← inputGap_eq_coordinateGap, ← inputWidth_eq_coordinateWidth]
  exact ⟨(add_pos hp hg).ne', (add_pos_of_pos_of_nonneg hg hw).ne'⟩

set_option maxHeartbeats 1400000 in
theorem rawSplicePoint_eq_actualFrame (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (d : ∀ v, Domain (T.arity v)) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ (d v).surface) :
    let B := singleAffineContraction (T.withComponentDomains d) (withComponentDomains_valid hT d) a r hr hr'
    T.rawSplicePoint hT a (fun w ↦ finiteCoordinate (d w)) r v (outputHalfPlaneCoordinate (d v) z) =
      outputHalfPlaneCoordinate (B.contraction.tree.domain (B.contraction.vertex v)) ((B.gauge v).toFun z) := by
  let T' := T.withComponentDomains d
  let hT' := withComponentDomains_valid hT d
  let B := singleAffineContraction T' hT' a r hr hr'
  by_cases hv : v = a.succ
  · subst v
    let x := d (T.parent a)
    let y := d a.succ
    let s := T.slot a
    let hc := childArity_pos hT a
    let e := B.contraction.tree.domain (B.contraction.vertex a.succ)
    have hg : B.gauge a.succ = childGauge x y s hc r hr := by
      change sewnGauge hT' a r hr a.succ = _
      rw [sewnGauge, ite_eq_left rfl]
      rfl
    have hOut : e.puncture 0 = 1 := (B.outputPoint_eq a.succ).symm.trans
      (by rw [hg]; exact childGauge_output x y s hc r hr)
    have hIm := signedChildUpper_im_nonneg x y s hc r hr hz
    have h := signedChildEmbed_eq_childGauge x y s hc r hr hz
    have hFrame : outputHalfPlaneCoordinate e ((B.gauge a.succ).toFun z) = signedChildUpper x y s hc r z := by
      unfold outputHalfPlaneCoordinate
      rw [outputFrame_toFun_eq, hOut, inv_one, one_mul, hg, ← h, signedChildEmbed, inverseCayley_cayley hIm]
    change T.rawSplicePoint hT a (fun w ↦ finiteCoordinate (d w)) r a.succ (outputHalfPlaneCoordinate y z) =
      outputHalfPlaneCoordinate e ((B.gauge a.succ).toFun z)
    rw [hFrame, rawSplicePoint, ite_eq_left rfl]
    rfl
  · rw [rawSplicePoint, ite_eq_right hv]
    have h := single_frame hT' a r hr hr' v hv z
    exact (congrArg inverseCayley h).symm

theorem rawSpliceAccepts_iff_actualCut (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (d : ∀ v, Domain (T.arity v)) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ (d v).surface) :
    T.rawSpliceAccepts hT a (fun w ↦ finiteCoordinate (d w)) r v (outputHalfPlaneCoordinate (d v) z) ↔
      z ∈ (singleAffineCutFamily (T.withComponentDomains d) (withComponentDomains_valid hT d) a r hr hr').region v := by
  let T' := T.withComponentDomains d
  let hT' := withComponentDomains_valid hT d
  change _ ↔ z ∈ singleCutRegion T' hT' a r hr v
  by_cases hv : v = a.succ
  · subst v
    let x := d (T.parent a)
    let y := d a.succ
    let s := T.slot a
    let hc := childArity_pos hT a
    rw [rawSpliceAccepts, ite_eq_left rfl, rawSplicePoint, ite_eq_left rfl, singleCutRegion, ite_eq_left rfl]
    change ‖signedChildUpper x y s hc r z - (coordinateCutCenter (finiteCoordinate x) s r : ℂ)‖ <
      coordinateOuterRadius (finiteCoordinate x) s r ↔ z ∈ childCut x y s hc r hr
    rw [← cutCenter_eq_coordinateCutCenter, ← outerRadius_eq_coordinateOuterRadius, ← signedChildCut_eq_childCut x y s hc r hr]
    exact ⟨fun h ↦ ⟨hz, h, add_I_ne_zero_of_im_nonneg (signedChildUpper_im_nonneg x y s hc r hr hz)⟩, fun h ↦ h.2.1⟩
  · rw [rawSpliceAccepts, ite_eq_right hv, singleCutRegion, ite_eq_right hv]
    dsimp only [T', withComponentDomains]
    by_cases hp : v = T.parent a
    · subst v
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [← innerRadius_eq_coordinateInnerRadius, ← cutCenter_eq_coordinateCutCenter]
      exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
    · rw [ite_eq_right hp, ite_eq_right hp]
      exact ⟨fun _ ↦ hz, fun _ ↦ trivial⟩

end JainFirst.NativeInterface.V2.DomainTree
