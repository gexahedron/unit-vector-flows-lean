module

public import JainFirst.NativeInterface.V2.AffineRecoveryBodies
public import JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
public import JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.StableNormalization
import Mathlib.Order.Preorder.Finite
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence

/-!
The recovered measurements solve the actual width and affine splice
recurrences. Exact sewing followed by the three-mark normalization then
returns the original normalized parent whenever the recovered scales fit
inside the chart's positive parameter range.
-/

open Function Set
open scoped BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- The explicit parent readback, including the inverse scale parameter. -/
def recoveryParameters (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) :
    SewingParameters T.edges T.bodyCount :=
  (fun e ↦ -Real.log (1 - 4 * T.recoverySewingScale hT d e), T.recoveryBodyCoordinates hT d)

theorem recoveryParameters_positive (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e < 1/4) : SewingPositive (T.recoveryParameters hT d) := by
  intro e
  let r := T.recoverySewingScale hT d e
  have h0 : 0 < 1 - 4*r := by linarith [h e]
  have h1 : 1 - 4*r < 1 := by linarith [T.recoverySewingScale_pos hT d e]
  exact neg_pos.mpr (Real.log_neg h0 h1)

private theorem oneNodeScale_recoveryParameters (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e < 1/4) (e : Fin T.edges) :
    oneNodeScale ((T.recoveryParameters hT d).1 e) = T.recoverySewingScale hT d e := by
  let r := T.recoverySewingScale hT d e
  have hr : 0 < 1 - 4*r := by linarith [h e]
  change (1 - Real.exp (- -Real.log (1 - 4*r))) / 4 = r
  rw [neg_neg, Real.exp_log hr]
  ring

private theorem nodalInput_eq_lastFlag_iff (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges+1)) (e : Fin T.edges) :
    T.nodalInput e = T.lastFlag hT v ↔ T.parent e = v ∧ T.lastInput e := by
  constructor
  · intro h
    have hv : T.parent e = v := congrArg Sigma.fst h
    have hI : (T.slot e).val = T.arity v - 1 := congrArg (fun x : T.InputFlag ↦ x.2.val) h
    refine ⟨hv, ?_⟩
    change (T.slot e).val + 1 = T.arity (T.parent e)
    have hA := congrArg T.arity hv
    have m := hT.1 v
    omega
  · rintro ⟨hv,h⟩
    apply dependentFin_ext T.arity hv
    change (T.slot e).val = T.arity v - 1
    change (T.slot e).val + 1 = T.arity (T.parent e) at h
    have hA := congrArg T.arity hv
    omega

private theorem recoveryFlagCoordinate_nodalInput (T : DomainTree O) (hT : T.Valid)
    (d : Domain T.sewnArity) (e : Fin T.edges) :
    T.recoveryFlagCoordinate hT d (T.nodalInput e) = T.recoveryFlagCoordinate hT d (T.firstFlag hT e.succ) := by
  unfold recoveryFlagCoordinate recoveryFlagIndex
  rw [leftmostExternal_nodalInput]

private theorem recoveryInputWidth_eq_span (T : DomainTree O) (hT : T.Valid)
    (d : Domain T.sewnArity) (v : Fin (T.edges+1)) :
    (T.recoveryFlagCoordinate hT d (T.lastFlag hT v) -
      T.recoveryFlagCoordinate hT d (T.firstFlag hT v)) / T.recoveryComponentScale hT d v =
      inputWidth (T.domain v) (arity_pos hT v) := by
  let a := T.firstFiniteCoordinate hT v
  let b := finiteCoordinate (T.domain v) (T.lastFlag hT v).2
  let S := T.recoveryComponentScale hT d v
  let L := T.recoveryFlagCoordinate hT d (T.firstFlag hT v)
  let R := T.recoveryFlagCoordinate hT d (T.lastFlag hT v)
  change (R-L)/S = b-a
  have h := recoveryLocalCoordinate_last T hT d v
  change a + (R-L)/S = b at h
  linarith only [h]

private theorem recoveryFullWidth_recurrence (T : DomainTree O) (hT : T.Valid)
    (d : Domain T.sewnArity) (v : Fin (T.edges+1)) :
    T.recoveryFullWidth hT d v = inputWidth (T.domain v) (arity_pos hT v) +
      ∑ e : Fin T.edges, if T.parent e = v ∧ T.lastInput e then
        T.recoveryEdgeDilation hT d e * T.recoveryFullWidth hT d e.succ else 0 := by
  classical
  let x := T.lastFlag hT v
  let L := T.recoveryFlagCoordinate hT d (T.firstFlag hT v)
  let R := T.recoveryFlagCoordinate hT d x
  let S := T.recoveryComponentScale hT d v
  let A := finiteCoordinate d (T.recoveryWidthIndex hT v)
  have hSpan : (R-L)/S = inputWidth (T.domain v) (arity_pos hT v) :=
    recoveryInputWidth_eq_span T hT d v
  by_cases h : ∃ e, T.nodalInput e = x
  · obtain ⟨e,he⟩ := h
    have hE := (nodalInput_eq_lastFlag_iff T hT v e).1 he
    have hR : R = T.recoveryFlagCoordinate hT d (T.firstFlag hT e.succ) := by
      change T.recoveryFlagCoordinate hT d x = _
      rw [← he]
      exact recoveryFlagCoordinate_nodalInput T hT d e
    have hA : T.recoveryWidthIndex hT v = T.recoveryWidthIndex hT e.succ := by
      unfold recoveryWidthIndex
      change T.recoveryExternalIndex hT (T.rightmostExternal hT x) = _
      rw [← he, rightmostExternal_nodalInput]
    have hSum : (∑ f : Fin T.edges, if T.parent f = v ∧ T.lastInput f then
        T.recoveryEdgeDilation hT d f * T.recoveryFullWidth hT d f.succ else 0) =
        T.recoveryEdgeDilation hT d e * T.recoveryFullWidth hT d e.succ := by
      rw [Finset.sum_eq_single e]
      · rw [ite_eq_left hE]
      · intro f _ hf
        apply ite_eq_right
        intro H
        exact hf (nodalInput_injective hT (((nodalInput_eq_lastFlag_iff T hT v f).2 H).trans he.symm))
      · simp
    rw [hSum, ← hSpan]
    change (A-L)/S = (R-L)/S + T.recoveryEdgeDilation hT d e * T.recoveryFullWidth hT d e.succ
    have hD : T.recoveryEdgeDilation hT d e * T.recoveryFullWidth hT d e.succ = (A-R)/S := by
      let Sc := T.recoveryComponentScale hT d e.succ
      change (Sc / T.recoveryComponentScale hT d (T.parent e)) *
        ((finiteCoordinate d (T.recoveryWidthIndex hT e.succ) -
          T.recoveryFlagCoordinate hT d (T.firstFlag hT e.succ)) / Sc) = _
      rw [hE.1, ← hA, ← hR]
      change (Sc/S) * ((A-R)/Sc) = (A-R)/S
      have hs : Sc ≠ 0 := (T.recoveryComponentScale_pos hT d e.succ).ne'
      have hv : S ≠ 0 := (T.recoveryComponentScale_pos hT d v).ne'
      field_simp [hs,hv]
    rw [hD]
    ring
  · have hA : A = R := by
      have hX : T.rightmostExternal hT x = T.leftmostExternal hT x := by
        rw [rightmostExternal, leftmostExternal, dite_eq_right h, dite_eq_right h]
      change finiteCoordinate d (T.recoveryExternalIndex hT (T.rightmostExternal hT x)) =
        finiteCoordinate d (T.recoveryExternalIndex hT (T.leftmostExternal hT x))
      rw [hX]
    have hSum : (∑ f : Fin T.edges, if T.parent f = v ∧ T.lastInput f then
        T.recoveryEdgeDilation hT d f * T.recoveryFullWidth hT d f.succ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      exact ite_eq_right fun H ↦ h ⟨f,(nodalInput_eq_lastFlag_iff T hT v f).2 H⟩
    rw [hSum,add_zero,← hSpan]
    change (A-L)/S = (R-L)/S
    rw [hA]

private theorem recoveryEdgeGap_last (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (e : Fin T.edges) (he : T.lastInput e) : T.recoveryEdgeGap hT d e = 1 := by
  unfold recoveryEdgeGap coordinateGap
  exact dite_eq_right (by
    rw [he]
    exact lt_irrefl _)

private theorem recovery_actualWidth (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e < 1/4) (v : Fin (T.edges+1)) :
    (T.withComponentDomains (T.recoveryBodyDomains hT d)).assembledWidth
      (withComponentDomains_valid hT (T.recoveryBodyDomains hT d)) (T.recoveryParameters hT d).1 v =
      T.recoveryFullWidth hT d v := by
  let ds := T.recoveryBodyDomains hT d
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  let p := T.recoveryParameters hT d
  change U.assembledWidth hU p.1 v = _
  rw [assembledWidth, recoveryFullWidth_recurrence]
  change inputWidth (ds v) (arity_pos hT v) + (∑ e : Fin T.edges,
    if T.parent e = v ∧ T.lastInput e then (2 * oneNodeScale (p.1 e)) *
      U.assembledWidth hU p.1 e.succ / (1 + U.assembledWidth hU p.1 e.succ) else 0) = _
  rw [recoveryBody_width]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with he
  · have hWidth := recovery_actualWidth T hT d h e.succ
    change U.assembledWidth hU p.1 e.succ = _ at hWidth
    rw [hWidth, oneNodeScale_recoveryParameters T hT d h]
    let W := T.recoveryFullWidth hT d e.succ
    let S := T.recoveryEdgeDilation hT d e
    change 2 * T.recoverySewingScale hT d e * W / (1 + W) = S * W
    unfold recoverySewingScale
    rw [recoveryEdgeGap_last T hT d e he.2]
    have hW : 1 + W ≠ 0 := (add_pos one_pos (T.recoveryFullWidth_pos hT d e.succ)).ne'
    change 2 * (S * (1 + W) / (2*1)) * W / (1 + W) = _
    field_simp [hW]
  · rfl
termination_by T.edges - v.val
decreasing_by
  have he : T.parent e = v ∧ T.lastInput e := by assumption
  have hv := hT.2.1 e
  rw [he.1] at hv
  have hE := e.isLt
  change v.val < e.succ.val at hv
  simp only [Fin.val_succ] at hv ⊢
  omega

private theorem recovery_actualDilation (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e < 1/4) (e : Fin T.edges) :
    let ds := T.recoveryBodyDomains hT d
    let U := T.withComponentDomains ds
    let hU := withComponentDomains_valid hT ds
    U.edgeDilation hU (T.recoveryParameters hT d).1 e = T.recoveryEdgeDilation hT d e := by
  dsimp only
  let ds := T.recoveryBodyDomains hT d
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  let p := T.recoveryParameters hT d
  let g := T.recoveryEdgeGap hT d e
  let W := T.recoveryFullWidth hT d e.succ
  let S := T.recoveryEdgeDilation hT d e
  change (2 * oneNodeScale (p.1 e)) * inputGap (ds (T.parent e)) (T.slot e) /
    (inputGap (ds (T.parent e)) (T.slot e) + U.assembledWidth hU p.1 e.succ) = S
  rw [recoveryBody_gap, recovery_actualWidth T hT d h e.succ, oneNodeScale_recoveryParameters T hT d h]
  change (2 * (S * (g + W) / (2*g))) * g / (g + W) = S
  have hg : 0 < g := T.recoveryEdgeGap_pos hT d e
  have hw : 0 < W := T.recoveryFullWidth_pos hT d e.succ
  field_simp [hg.ne', (add_pos hg hw).ne']

private def recoveryToParent (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) (x : ℝ) : ℝ :=
  T.recoveryFlagCoordinate hT d (T.firstFlag hT v) +
    T.recoveryComponentScale hT d v * (x - T.firstFiniteCoordinate hT v)

private theorem recoveryToParent_local (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) (i : Fin (T.arity v)) :
    recoveryToParent T hT d v (finiteCoordinate (T.recoveryBodyDomains hT d v) i) =
      T.recoveryFlagCoordinate hT d ⟨v,i⟩ := by
  rw [recoveryBody_finiteCoordinate]
  let S := T.recoveryComponentScale hT d v
  let a := T.firstFiniteCoordinate hT v
  let b := T.recoveryFlagCoordinate hT d (T.firstFlag hT v)
  let c := T.recoveryFlagCoordinate hT d ⟨v,i⟩
  have hs : S ≠ 0 := (T.recoveryComponentScale_pos hT d v).ne'
  change b + S * (a + (c-b)/S - a) = c
  field_simp [hs]
  ring

private theorem recovery_actualFirst (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) :
    let ds := T.recoveryBodyDomains hT d
    (T.withComponentDomains ds).firstFiniteCoordinate (withComponentDomains_valid hT ds) v =
      T.firstFiniteCoordinate hT v := by
  change finiteCoordinate (T.recoveryBodyDomains hT d v) (T.firstFlag hT v).2 = _
  rw [recoveryBody_finiteCoordinate, recoveryLocalCoordinate_first]

private theorem recovery_edgeAffine (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e < 1/4) (e : Fin T.edges) (x : ℝ) :
    let ds := T.recoveryBodyDomains hT d
    let U := T.withComponentDomains ds
    let hU := withComponentDomains_valid hT ds
    recoveryToParent T hT d (T.parent e) (U.edgeCoordinate hU (T.recoveryParameters hT d).1 e x) =
      recoveryToParent T hT d e.succ x := by
  dsimp only
  let ds := T.recoveryBodyDomains hT d
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  let p := T.recoveryParameters hT d
  let y := finiteCoordinate (ds (T.parent e)) (T.slot e)
  let a := T.firstFiniteCoordinate hT e.succ
  let S := T.recoveryComponentScale hT d (T.parent e)
  let C := T.recoveryComponentScale hT d e.succ
  have hS : S ≠ 0 := (T.recoveryComponentScale_pos hT d (T.parent e)).ne'
  have hMatch := recoveryToParent_local T hT d (T.parent e) (T.slot e)
  change recoveryToParent T hT d (T.parent e) y = T.recoveryFlagCoordinate hT d (T.nodalInput e) at hMatch
  rw [recoveryFlagCoordinate_nodalInput] at hMatch
  change recoveryToParent T hT d (T.parent e)
    (y + U.edgeDilation hU p.1 e * (x - U.firstFiniteCoordinate hU e.succ)) = _
  rw [recovery_actualDilation T hT d h e, recovery_actualFirst T hT d e.succ]
  have hD : S * T.recoveryEdgeDilation hT d e = C := by
    change S * (C/S) = C
    field_simp [hS]
  change recoveryToParent T hT d (T.parent e) (y + T.recoveryEdgeDilation hT d e * (x-a)) =
    T.recoveryFlagCoordinate hT d (T.firstFlag hT e.succ) + C * (x-a)
  rw [← hMatch]
  have H : recoveryToParent T hT d (T.parent e) (y + T.recoveryEdgeDilation hT d e * (x-a)) =
      recoveryToParent T hT d (T.parent e) y + (S * T.recoveryEdgeDilation hT d e) * (x-a) := by
    unfold recoveryToParent
    dsimp only [S]
    ring
  rw [H,hD]

private theorem recovery_absoluteAffine (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e < 1/4) (v : Fin (T.edges+1)) (x : ℝ) :
    recoveryToParent T hT d 0 ((T.withComponentDomains (T.recoveryBodyDomains hT d)).absoluteCoordinate
      (withComponentDomains_valid hT (T.recoveryBodyDomains hT d)) (T.recoveryParameters hT d).1 v x) =
      recoveryToParent T hT d v x := by
  let ds := T.recoveryBodyDomains hT d
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  let p := T.recoveryParameters hT d
  change recoveryToParent T hT d 0 (U.absoluteCoordinate hU p.1 v x) = _
  cases hv : v using Fin.cases with
  | zero =>
    unfold absoluteCoordinate
    rw [affinePathCoefficients_zero]
    simp only [one_mul,add_zero]
  | succ e =>
    rw [absoluteCoordinate_child]
    exact (recovery_absoluteAffine T hT d h (T.parent e) (U.edgeCoordinate hU p.1 e x)).trans
      (recovery_edgeAffine T hT d h e x)
termination_by v.val
decreasing_by
  have hl : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using hl

private theorem stableNormalize_of_raw_affine {n : ℕ} (hn : 2 ≤ n) (raw d : Domain n)
    (hd : d ∈ NormalizedDomain n) (L S a : ℝ)
    (h : ∀ i : Fin n, finiteCoordinate d i = L + S * (finiteCoordinate raw i - a)) :
    (stableNormalizedDomain hn raw).val = d := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨n-1, by omega⟩
  let W := inputWidth raw (by omega : 1 ≤ n)
  let A := triangleCayleyCoordinate normalizedTriangle 1
  let B := triangleCayleyCoordinate normalizedTriangle 2
  have hI : finiteCoordinate d i = A := by
    change boundaryCayleyCoordinate (d.angle i.succ - d.angle 0) = _
    rw [hd.2.2 _ rfl, hd.1]
    rfl
  have hJ : finiteCoordinate d j = B := by
    have hLast : j.succ = Fin.last n := Fin.ext (by
      change n-1+1 = n
      omega)
    change boundaryCayleyCoordinate (d.angle j.succ - d.angle 0) = _
    rw [hLast, hd.2.1, hd.1]
    rfl
  have hW : B - A = S * W := by
    rw [← hJ, ← hI, h j, h i]
    change (L + S * (finiteCoordinate raw j - a)) - (L + S * (finiteCoordinate raw i - a)) =
      S * (finiteCoordinate raw j - finiteCoordinate raw i)
    ring
  have hS : (B-A)/W = S := by
    rw [hW]
    exact mul_div_cancel_right₀ _ (inputWidth_pos_of_stable raw hn _).ne'
  let e := (stableNormalizedDomain hn raw).val
  have hE (t : Fin n) : finiteCoordinate e t = finiteCoordinate d t := by
    rw [stableNormalizedDomain_finiteCoordinate]
    change A + ((B-A)/W) * (finiteCoordinate raw t - finiteCoordinate raw i) = _
    rw [hS, ← hI, h i, h t]
    ring
  have hz : e.angle 0 = d.angle 0 := (stableNormalizedDomain hn raw).property.1.trans hd.1.symm
  apply domain_eq_of_angles
  funext t
  refine Fin.cases hz (fun r ↦ ?_) t
  rw [← finiteCoordinate_reads_angle e r, ← finiteCoordinate_reads_angle d r, hz, hE]

set_option maxHeartbeats 2200000 in
/-- The actual positive affine sewing chart returns every normalized parent
whose recovered scales lie in the range of its sewing parameter. -/
theorem affineNormalizedBodyParent_recovery (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (hd : d ∈ NormalizedDomain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e < 1/4) :
    (T.affineNormalizedBodyParent hT (T.recoveryParameters hT d)).val = d := by
  let ds := T.recoveryBodyDomains hT d
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  let p := T.recoveryParameters hT d
  let hp := T.recoveryParameters_positive hT d h
  let raw := T.affineBodyPositiveDomain hT p hp
  let A := recoveryToParent T hT d 0
  let K : T.ExternalInput ≃ Fin T.sewnArity := U.affineParentExternalIndex hU p hp
  let J := T.recoveryExternalIndex hT
  have hBody : T.bodyDomains hT p.2 = ds := T.bodyDomains_recoveryBodyCoordinates hT d
  have hRaw : U.affineParentDomain hU p hp = raw := by
    apply eq_of_heq
    have H := T.affineBodyPositiveDomain_heq hT p hp
    dsimp only at H
    rw [hBody] at H
    exact H
  have hA : StrictMono A := by
    intro a b hab
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hab _)
      (T.recoveryComponentScale_pos hT d 0)) _
  have hExternal (x : T.ExternalInput) : A (finiteCoordinate raw (K x)) = finiteCoordinate d (J x) := by
    have H := affineExternalCoordinate_eq U hU p hp x
    change U.absoluteCoordinate hU p.1 x.val.1 (finiteCoordinate (ds x.val.1) x.val.2) =
      finiteCoordinate (U.affineParentDomain hU p hp) (K x) at H
    rw [hRaw] at H
    rw [← H]
    have hA := recovery_absoluteAffine T hT d h x.val.1 (finiteCoordinate (ds x.val.1) x.val.2)
    have hB := recoveryToParent_local T hT d x.val.1 x.val.2
    change recoveryToParent T hT d x.val.1 (finiteCoordinate (ds x.val.1) x.val.2) =
      T.recoveryFlagCoordinate hT d x.val at hB
    have hx : ¬ ∃ e, T.nodalInput e = x.val := x.property
    have hX : T.leftmostExternal hT x.val = x := by
      rw [leftmostExternal, dite_eq_right hx]
    have hY : T.recoveryFlagCoordinate hT d x.val = finiteCoordinate d (J x) := by
      unfold recoveryFlagCoordinate recoveryFlagIndex
      rw [hX]
    exact hA.trans (hB.trans hY)
  have hOrder : StrictMono (K ∘ J.symm) := by
    intro i j hij
    have H : finiteCoordinate d (J (J.symm i)) < finiteCoordinate d (J (J.symm j)) := by
      rw [J.apply_symm_apply,J.apply_symm_apply]
      exact (coordinate_strictMono d) hij
    rw [← hExternal (J.symm i), ← hExternal (J.symm j)] at H
    exact (coordinate_strictMono raw).lt_iff_lt.1 (hA.lt_iff_lt.1 H)
  have hIndex (x : T.ExternalInput) : K x = J x := by
    have H := congrFun hOrder.eq_id (J x)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using H
  have hMark (i : Fin T.sewnArity) : A (finiteCoordinate raw i) = finiteCoordinate d i := by
    obtain ⟨x,hx⟩ := J.surjective i
    have H := hExternal x
    rw [hIndex x,hx] at H
    exact H
  rw [affineNormalizedBodyParent_positive T hT p hp]
  exact stableNormalize_of_raw_affine (T.sewnArity_stable hT) raw d hd
    (T.recoveryFlagCoordinate hT d (T.firstFlag hT 0)) (T.recoveryComponentScale hT d 0)
    (T.firstFiniteCoordinate hT 0) (fun i ↦ (hMark i).symm)

end JainFirst.NativeInterface.V2.DomainTree

