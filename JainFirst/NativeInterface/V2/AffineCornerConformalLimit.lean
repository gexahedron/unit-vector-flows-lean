module

public import JainFirst.NativeInterface.V2.AffineCornerClusterExtrema
public import JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineCornerClusterExtrema
import all JainFirst.NativeInterface.V2.AffineCornerClusters
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V4.Coherence
import JainFirst.Floer.V4.RelativeRescaling

/-!
# Labelled conformal limits of the actual affine corners

The fully sewn parent uses the fixed ordered external flags. Every corner
uses the exact connected-fibre contraction and the same origin gauges for
the marked points, side labels, and both retained-node limits.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem sewingArity_stable (T : DomainTree O) (hT : T.Valid) (b : ℕ) : 2 ≤ T.sewnArity := by
  let p := T.unitSewingParameter b
  let hp := T.unitSewingParameter_positive b
  exact ((T.affineContract hT p (fun e ↦ (hp e).le)).contraction.valid.1 0).trans_eq
    (affineContract_positive_root_arity T hT p hp)

private theorem as_componentLimit {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (X : Fin (n+1) → O) (Y : Fin (m+1) → O)
    (ds : ℕ → Domain n) (d : Domain m) (φ : ℕ → DiscAutomorphism) (π : Fin (n+1) → Fin (m+1))
    (hSurj : Surjective π) (hZero : π 0 = 0)
    (hmark : ∀ i, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop (𝓝 (d.puncture (π i))))
    (hside : ∀ i z, z ∈ d.side i → ∀ᶠ k in atTop,
      ∃ j, (φ k).toFun z ∈ (ds k).side j ∧ FloerGeometry.sideLabels X j = FloerGeometry.sideLabels Y i) :
    ∃ (r s : ℕ) (hn' : n = r + 1) (hm' : m = s + 1),
      ∃ ρ : Fin (r + 2) → Fin (s + 2),
        Floer.V4.ComponentLimit
          (fun i ↦ X (Fin.cast (congrArg (· + 1) hn'.symm) i))
          (fun i ↦ Y (Fin.cast (congrArg (· + 1) hm'.symm) i))
          (fun k ↦ hn' ▸ ds k) (hm' ▸ d) φ ρ := by
  cases n with
  | zero => omega
  | succ r =>
    cases m with
    | zero => omega
    | succ s => exact ⟨r,s,rfl,rfl,π,hSurj,hZero,hmark,hside⟩

private theorem exactClusterEndpoints (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (i : Fin ((T.affineContract hT p hp).contraction.tree.arity v))
    (π : Fin (T.sewnArity + 1) → Fin ((T.affineContract hT p hp).contraction.tree.arity v+1))
    (hπ : ∀ j, Tendsto (fun k ↦ (T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
       ((T.affineParentDomain hT (seq k) (hseq k)).puncture j))
      atTop (𝓝 (((T.affineContract hT p hp).contraction.tree.domain v).puncture (π j)))) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    let X := T.affineParentLabels hT b
    let Y := U.labels v
    (∃ l : Fin T.sewnArity, π l.succ = i.succ ∧
      (∀ j < l, π j.succ ≠ i.succ) ∧ X l.castSucc = Y i.castSucc) ∧
    (∃ r : Fin T.sewnArity, π r.succ = i.succ ∧
      (∀ j, r < j → π j.succ ≠ i.succ) ∧ X r.succ = Y i.succ) := by
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  let X := T.affineParentLabels hT b
  let Y := U.labels v
  let x := A.contraction.inputs.symm ⟨v,i⟩
  let q := T.unitSewingParameter b
  let hq := T.unitSewingParameter_positive b
  let J := T.affineParentExternalIndex hT q hq
  let u := T.leftmostExternal hT x.val
  let w := T.rightmostExternal hT x.val
  let l := J u
  let r := J w
  have hX : A.contraction.inputs x = ⟨v,i⟩ := A.contraction.inputs.apply_symm_apply ⟨v,i⟩
  have hSide := A.contraction.input_labels x
  rw [hX] at hSide
  have hLeft := affineCorner_keptFlag_tendsto T hT p hp seq hseq hlim x
  have hRight := affineCorner_keptFlagRight_tendsto T hT p hp seq hseq hlim x
  dsimp only at hLeft hRight
  rw [hX] at hLeft hRight
  have hl : π l.succ = i.succ := (V4.polygonDomain_puncture_injective (U.domain v))
    (tendsto_nhds_unique (hπ l.succ) (hLeft.congr fun k ↦ by
      rw [T.affineParentExternalIndex_eq hT (seq k) q (hseq k) hq]))
  have hr : π r.succ = i.succ := (V4.polygonDomain_puncture_injective (U.domain v))
    (tendsto_nhds_unique (hπ r.succ) (hRight.congr fun k ↦ by
      rw [T.affineParentExternalIndex_eq hT (seq k) q (hseq k) hq]))
  have hB (j : Fin T.sewnArity) (h : π j.succ = i.succ) : l ≤ j ∧ j ≤ r := by
    have H := hπ j.succ
    rw [h] at H
    exact T.affineCorner_finiteCluster_bounds hT p hp seq hseq hlim v i j H
  have hL : X l.castSucc = Y i.castSucc :=
    (congrArg Prod.fst (T.affineParentExternalIndex_labels hT q hq u)).trans
      ((T.leftmostExternal_label hT x.val).trans (congrArg Prod.fst hSide.symm))
  have hR : X r.succ = Y i.succ :=
    (congrArg Prod.snd (T.affineParentExternalIndex_labels hT q hq w)).trans
      ((T.rightmostExternal_label hT x.val).trans (congrArg Prod.snd hSide.symm))
  exact ⟨⟨l,hl,fun j hj h ↦ (not_le_of_gt hj) (hB j h).1,hL⟩,
    ⟨r,hr,fun j hj h ↦ (not_le_of_gt hj) (hB j h).2,hR⟩⟩

set_option maxHeartbeats 1800000 in
/-- The actual fully sewn affine parents converge to the actual mixed corner
with its ordered labels and retained nodes. -/
theorem affineContract_corner_conformalLimit (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p)) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    let ds (k : ℕ) := T.affineParentDomain hT (seq k) (hseq k)
    let φ (v : Fin (U.edges+1)) (k : ℕ) := T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v
    TreeConformalLimit (T.affineParentLabels hT b) ds U φ := by
  dsimp only
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  let X := T.affineParentLabels hT b
  let ds (k : ℕ) := T.affineParentDomain hT (seq k) (hseq k)
  let φ (v : Fin (U.edges+1)) (k : ℕ) := T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v
  have hn : 1 ≤ T.sewnArity := (by decide : 1 ≤ 2).trans (sewingArity_stable T hT b)
  refine ⟨A.contraction.valid, A.contraction.parent_arity.symm, ?_,
    T.affineContract_retainedNodeLimits hT p hp seq hseq hlim⟩
  intro v
  let d := U.domain v
  let a := A.contraction.origin v
  let Y := U.labels v
  let E (k : ℕ) := T.affinePathCoefficients hT (seq k).1 a
  let F (k : ℕ) : BoundaryAffine := ⟨(E k).1, affinePathScale_pos T hT (seq k).1 (hseq k) a, (E k).2⟩
  let c (k : ℕ) := T.affineCornerPulledCoordinate hT p (seq k) hp (hseq k) v
  have hm : 1 ≤ U.arity v := (by decide : 1 ≤ 2).trans (A.contraction.valid.1 v)
  obtain ⟨π,hπSurj,hπZero,hπ⟩ := T.affineCorner_markedClusters hT p hp seq hseq hlim v
  have hSide := labelledSides_of_affine_clusterExtrema hn hm X Y ds d (φ v) π F c
    (fun k ↦ T.affineCornerPulledCoordinate_strictMono hT p (seq k) hp (hseq k) v)
  refine as_componentLimit hn hm X Y ds d (φ v) π hπSurj hπZero hπ (hSide ?_ ?_ ?_ hπ ?_ ?_)
  · intro k j
    have hs : (E k).1 ≠ 0 := (affinePathScale_pos T hT (seq k).1 (hseq k) a).ne'
    change finiteCoordinate (ds k) j =
      (E k).1 * ((finiteCoordinate (ds k) j - (E k).2) / (E k).1) + (E k).2
    field_simp [hs]
    ring
  · intro k x
    exact T.affineCornerGauge_real hT p (seq k) hp (hseq k) v x
  · intro k j
    have h := T.affineCornerPulledCoordinate_puncture hT p (seq k) hp (hseq k) v j
    change (φ v k).invFun ((ds k).puncture j.succ) = (outputFrame d).invFun (realBoundaryPoint (c k j)) at h
    rw [h, (outputFrame d).inverse.2 (realBoundaryPoint_mem_closed _)]
  · intro i
    exact (exactClusterEndpoints T hT p hp seq hseq hlim v i π hπ).1
  · intro i hi
    have H := (exactClusterEndpoints T hT p hp seq hseq hlim v i π hπ).2
    obtain ⟨j,hj,hLast,hLabel⟩ := H
    have hI : i.succ = Fin.last (U.arity v) := Fin.ext (by simpa only [Fin.val_succ, Fin.val_last] using hi)
    exact ⟨j,hj,hLast,hLabel.trans (congrArg Y hI)⟩

/-- Install the exact mixed corner certificate on a total family agreeing
with the actual positive affine parents. -/
theorem affineContract_trackedCornerLimit_of_parent_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (parent : SewingParameters T.edges b → Domain T.sewnArity)
    (hParent : ∀ q (hq : SewingPositive q), parent q = T.affineParentDomain hT q hq) :
    TrackedCornerLimit T hT (T.affineParentLabels hT b) parent p := by
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  refine ⟨A.contraction, T.affineContract_ordered hT p hp, ?_⟩
  intro seq hseq hlim
  let φ (v : Fin (U.edges+1)) (k : ℕ) := T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v
  have h : (fun k ↦ parent (seq k)) = (fun k ↦ T.affineParentDomain hT (seq k) (hseq k)) :=
    funext fun k ↦ hParent (seq k) (hseq k)
  refine ⟨φ, ?_⟩
  rw [h]
  exact affineContract_corner_conformalLimit T hT p hp seq hseq hlim

end JainFirst.NativeInterface.V2.DomainTree

