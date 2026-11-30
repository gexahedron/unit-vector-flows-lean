module

public import JainFirst.NativeInterface.V2.AffineCornerMarkerLimits
public import JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineCornerMarkerLimits
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineFibreRelativeLimits
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.NestedChainPlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import JainFirst.Floer.V4.RelativeRescaling
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
The actual corner clusters are surjective. Every surviving input flag has
an external witness in the fully sewn parent, obtained by following first
child flags. Its marked-point limit follows from same-fibre convergence.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

private theorem affineCorner_keptFlag_witness_tendsto (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (x : T.KeptInput {e | p.1 e = 0}) (u : T.ExternalInput) (c : ℕ → ℂ)
    (hc : ∀ k, c k ∈ closedDisc) (hC : Tendsto c atTop (𝓝 (T.inputPoint x.val)))
    (hSide : ∀ k, let G := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge
      (G u.val.1).toFun (T.inputPoint u.val) = (G x.val.1).toFun (c k)) :
    let A := T.affineContract hT p hp
    let y := A.contraction.inputs x
    Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) y.1).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture
        (T.affineParentExternalIndex hT (seq k) (hseq k) u).succ))
      atTop (𝓝 (A.contraction.tree.inputPoint y)) := by
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  let y := A.contraction.inputs x
  let a := A.contraction.origin y.1
  let w := x.val.1
  let c₀ := T.inputPoint x.val
  let G₀ := A.gauge
  let G (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge
  let f (k : ℕ) := relativeGauge (G k) a w
  let f₀ := relativeGauge G₀ a w
  have hc₀ : c₀ ∈ closedDisc := sphere_subset_closedBall ((T.domain w).puncture_mem_discBoundary _)
  have hF : A.contraction.vertex a = A.contraction.vertex w :=
    (A.contraction.vertex_origin y.1).trans (A.contraction.input_vertex x)
  have hCW := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hC (Eventually.of_forall hc)
  have h := (T.affineContract_relativeGauge_fibre_uniform hT seq p hseq hp hlim a w hF).tendsto_comp
    (f₀.continuous _ hc₀) hCW
  have hw : ∀ᶠ k in atTop, (f k).toFun (c k) ∈ closedDisc :=
    Eventually.of_forall fun k ↦ (f k).mapsTo_closed (hc k)
  have hWithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h hw
  have H := ((G₀ a).continuous _ (f₀.mapsTo_closed hc₀)).tendsto.comp hWithin
  change Tendsto (fun k ↦ (G₀ a).toFun ((G k a).invFun ((G k w).toFun (c k)))) atTop
    (𝓝 ((G₀ a).toFun ((G₀ a).invFun ((G₀ w).toFun c₀)))) at H
  rw [(G₀ a).inverse.2 ((G₀ w).mapsTo_closed hc₀), A.inputPoint_eq x] at H
  refine H.congr (fun k ↦ ?_)
  have hMark := T.affineParentExternalIndex_puncture hT (seq k) (hseq k) u
  change (T.affineParentDomain hT (seq k) (hseq k)).puncture
    (T.affineParentExternalIndex hT (seq k) (hseq k) u).succ = (G k u.val.1).toFun (T.inputPoint u.val) at hMark
  exact congrArg ((G₀ a).toFun ∘ (G k a).invFun) ((hMark.trans (hSide k)).symm)

private theorem affineCorner_keptFlag_tendsto (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (x : T.KeptInput {e | p.1 e = 0}) :
    let A := T.affineContract hT p hp
    let y := A.contraction.inputs x
    let u := T.leftmostExternal hT x.val
    Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) y.1).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture
        (T.affineParentExternalIndex hT (seq k) (hseq k) u).succ))
      atTop (𝓝 (A.contraction.tree.inputPoint y)) :=
  affineCorner_keptFlag_witness_tendsto T hT p hp seq hseq hlim x (T.leftmostExternal hT x.val)
    (fun _ ↦ T.inputPoint x.val) (fun _ ↦ sphere_subset_closedBall ((T.domain x.val.1).puncture_mem_discBoundary _))
    tendsto_const_nhds (fun k ↦ T.affineContract_leftmostExternal_point hT (seq k) (hseq k) x.val)

private theorem flagRightCoordinate_kept_tendsto (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hlim : Tendsto seq atTop (𝓝 p))
    (x : T.KeptInput {e | p.1 e = 0}) :
    Tendsto (fun k ↦ T.flagRightCoordinate hT (seq k).1 x.val) atTop
      (𝓝 (finiteCoordinate (T.domain x.val.1) x.val.2)) := by
  classical
  let a := finiteCoordinate (T.domain x.val.1) x.val.2
  have hseq := sewingParameter_coordinates_tendsto T hlim
  by_cases h : ∃ e, T.nodalInput e = x.val
  · let e := h.choose
    have he : p.1 e = 0 := by
      by_contra hn
      exact x.property e hn h.choose_spec
    have h₁ := edgeDilation_tendsto T hT (fun k ↦ (seq k).1) p.1 hp hseq e
    rw [edgeDilation_zero T hT p.1 e he] at h₁
    have h₂ := assembledWidth_tendsto T hT (fun k ↦ (seq k).1) p.1 hp hseq e.succ
    have H := (tendsto_const_nhds (x := a)).add (h₁.mul h₂)
    simpa only [flagRightCoordinate, dite_eq_left h, zero_mul, add_zero] using H
  · simpa only [flagRightCoordinate, dite_eq_right h, add_zero] using tendsto_const_nhds

private theorem affineCorner_keptFlagRight_tendsto (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (x : T.KeptInput {e | p.1 e = 0}) :
    let A := T.affineContract hT p hp
    let y := A.contraction.inputs x
    let u := T.rightmostExternal hT x.val
    Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) y.1).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture
        (T.affineParentExternalIndex hT (seq k) (hseq k) u).succ))
      atTop (𝓝 (A.contraction.tree.inputPoint y)) := by
  let d := T.domain x.val.1
  let L := outputFrame d
  let c (k : ℕ) := L.invFun (realBoundaryPoint (T.flagRightCoordinate hT (seq k).1 x.val))
  have hc (k : ℕ) : c k ∈ closedDisc := L.mapsTo_closed_inv (realBoundaryPoint_closed _)
  have hC : Tendsto c atTop (𝓝 (T.inputPoint x.val)) := by
    have h₀ := flagRightCoordinate_kept_tendsto T hT p hp seq hlim x
    have h := (outputFrame_invFun_isometry d).continuous.continuousAt.tendsto.comp
      (NestedChainPlumbing.realBoundaryPoint_continuous.continuousAt.tendsto.comp h₀)
    change Tendsto c atTop (𝓝 (L.invFun (realBoundaryPoint (finiteCoordinate d x.val.2)))) at h
    rwa [outputFrame_inv_input] at h
  exact affineCorner_keptFlag_witness_tendsto T hT p hp seq hseq hlim x (T.rightmostExternal hT x.val)
    c hc hC (fun k ↦ T.affineContract_rightmostExternal_point hT (seq k) (hseq k) x.val)

/-- Every component of every actual affine corner has a surjective limit
cluster map taking the parent output to the component output. -/
theorem affineCorner_markedClusters (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    let f (i : Fin (T.sewnArity + 1)) (k : ℕ) :=
      (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
        ((T.affineParentDomain hT (seq k) (hseq k)).puncture i)
    ∃ π : Fin (T.sewnArity + 1) → Fin (U.arity v + 1), Surjective π ∧ π 0 = 0 ∧
      ∀ i, Tendsto (f i) atTop (𝓝 ((U.domain v).puncture (π i))) := by
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  let f (i : Fin (T.sewnArity + 1)) (k : ℕ) :=
    (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
      ((T.affineParentDomain hT (seq k) (hseq k)).puncture i)
  choose π hπ using T.affineCorner_puncture_has_limit hT p hp seq hseq hlim v
  have h₀ : Tendsto (f 0) atTop (𝓝 ((U.domain v).puncture 0)) :=
    tendsto_const_nhds.congr (fun k ↦ (T.affineCornerGauge_output hT p (seq k) hp (hseq k) v).symm)
  have hπ₀ : π 0 = 0 := (V4.polygonDomain_puncture_injective (U.domain v))
    (tendsto_nhds_unique (hπ 0) h₀)
  refine ⟨π, ?_, hπ₀, hπ⟩
  intro i
  refine Fin.cases ⟨0,hπ₀⟩ (fun j ↦ ?_) i
  let x := A.contraction.inputs.symm ⟨v,j⟩
  have hX : A.contraction.inputs x = ⟨v,j⟩ := A.contraction.inputs.apply_symm_apply ⟨v,j⟩
  let u := T.leftmostExternal hT x.val
  let q := T.unitSewingParameter b
  let hq := T.unitSewingParameter_positive b
  let l := T.affineParentExternalIndex hT q hq u
  have H := affineCorner_keptFlag_tendsto T hT p hp seq hseq hlim x
  dsimp only at H
  rw [hX] at H
  have h : Tendsto (f l.succ) atTop (𝓝 ((U.domain v).puncture j.succ)) := by
    refine H.congr (fun k ↦ ?_)
    have hIndex := T.affineParentExternalIndex_eq hT (seq k) q (hseq k) hq
    change f (T.affineParentExternalIndex hT (seq k) (hseq k) u).succ k = f l.succ k
    rw [hIndex]
  exact ⟨l.succ, (V4.polygonDomain_puncture_injective (U.domain v))
    (tendsto_nhds_unique (hπ l.succ) h)⟩

end JainFirst.NativeInterface.V2.DomainTree

