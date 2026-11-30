module

public import JainFirst.NativeInterface.V2.SingleComponentTreeLabels
public import JainFirst.NativeInterface.V2.SingleComponentLandmarks
public import JainFirst.NativeInterface.V2.AffineRecoveryFrameMeasurements
public import JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.SingleComponentTreeLabels
import all JainFirst.NativeInterface.V2.SingleComponentBlockLayout
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.SingleComponentLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryFrameMeasurements
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.Floer.V4.Coherence

/-! Exactly the observed body's recovered coordinates converge. The two
exterior groups in that same measured frame escape to their appropriate
infinite ends. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.SingleComponentRecovery

open Floer DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
  {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

abbrev layout := componentLimit_blockLayout hm hφ
abbrev tree := (layout hm hφ).observedTree X Y d

local notation "L" => (layout hm hφ)
local notation "T" => (tree hm hφ)
local notation "v" => ComponentBlockLayout.center (layout hm hφ)

theorem valid : (T).Valid :=
  (L).observedTree_valid hm X Y d (componentLimit_blockEndLabels hm hφ).1 (componentLimit_blockEndLabels hm hφ).2

theorem parentArity : (T).sewnArity = n+1 :=
  (L).observedTree_sewnArity X Y d (valid hm hφ)

theorem centerArity : (T).arity v = m+1 := (L).sourceArity_center

local notation "hT" => (valid hm hφ)
local notation "hA" => (parentArity hm hφ)
local notation "hC" => (centerArity hm hφ)

def typedParent (k : ℕ) : Domain (T).sewnArity :=
  cast (congrArg Domain (hA).symm) (ds k)

private theorem typedParent_heq (k : ℕ) :
    HEq (typedParent hm hφ k) (ds k) := by
  unfold typedParent
  exact cast_heq _ _

private theorem typedParent_coordinate (k : ℕ) (i : Fin (T).sewnArity) :
    finiteCoordinate (typedParent hm hφ k) i =
      finiteCoordinate (ds k) (Fin.cast hA i) :=
  finiteCoordinate_eq_of_heq hA (typedParent_heq hm hφ k) rfl

theorem typedParent_puncture (k : ℕ) (i : Fin ((T).sewnArity+1)) :
    (typedParent hm hφ k).puncture i =
      (ds k).puncture (Fin.cast (congrArg (·+1) hA) i) :=
  TwoEdgeCorner.puncture_eq_of_heq_domains hA (typedParent_heq hm hφ k) rfl

theorem centerDomain_heq : HEq ((T).domain v) d := (L).observedTree_center_domain X Y d

private theorem center_coordinate (i : Fin ((T).arity v)) :
    finiteCoordinate ((T).domain v) i = finiteCoordinate d (Fin.cast hC i) :=
  finiteCoordinate_eq_of_heq hC (centerDomain_heq hm hφ) rfl

theorem centerFlagIndex (i : Fin ((T).arity v)) :
    Fin.cast hA ((T).recoveryFlagIndex hT ⟨v,i⟩) = (L).first (Fin.cast hC i) := by
  apply Fin.ext
  change ((T).recoveryFlagIndex hT ⟨v,i⟩).val = _
  rw [(L).recoveryFlagIndex_eq_portInterval X Y d hT, (L).portInterval_center (rfl : v = v)]

theorem centerWidthIndex :
    Fin.cast hA ((T).recoveryWidthIndex hT v) = (L).last (Fin.last m) := by
  apply Fin.ext
  change ((T).recoveryWidthIndex hT v).val = _
  rw [(L).recoveryWidthIndex_eq_portInterval X Y d hT _ ((L).external_portInterval_singleton X Y d),
    (L).portInterval_center (rfl : v = v)]
  have hI : Fin.cast hC ((T).lastFlag hT v).2 = Fin.last m := by
    apply Fin.ext
    have hL : ((T).lastFlag hT v).2.val + 1 = (T).arity v :=
      congrArg Fin.val (lastFlag_succ_eq (T) hT v)
    change ((T).lastFlag hT v).2.val = m
    have hAr : (T).arity v = m+1 := hC
    omega
  rw [hI]

private theorem centralWidth :
    inputWidth ((T).domain v) (arity_pos hT v) = ComponentCalibration.width d := by
  have hLast : Fin.cast hC ((T).lastFlag hT v).2 = Fin.last m := by
    apply Fin.ext
    have hL : ((T).lastFlag hT v).2.val + 1 = (T).arity v :=
      congrArg Fin.val (lastFlag_succ_eq (T) hT v)
    change ((T).lastFlag hT v).2.val = m
    have hAr : (T).arity v = m+1 := hC
    omega
  have hFirst : Fin.cast hC ((T).firstFlag hT v).2 = 0 := Fin.ext rfl
  change finiteCoordinate ((T).domain v) ((T).lastFlag hT v).2 -
    finiteCoordinate ((T).domain v) ((T).firstFlag hT v).2 = _
  rw [center_coordinate hm hφ, center_coordinate hm hφ, hFirst,hLast]
  rfl

theorem centerPulledCoordinate (k : ℕ) (j : Fin (T).sewnArity) :
    (T).recoveryPulledCoordinate hT (typedParent hm hφ k) v j =
      ComponentCalibration.coordinate d (ds k) ((L).first 0) ((L).first (Fin.last m)) (Fin.cast hA j) := by
  let ds' := typedParent hm hφ k
  let a := ((T).firstFlag hT v).2
  let b := ((T).lastFlag hT v).2
  have hFirst : Fin.cast hC a = 0 := Fin.ext rfl
  have hLast : Fin.cast hC b = Fin.last m := by
    apply Fin.ext
    have hL : b.val + 1 = (T).arity v := congrArg Fin.val (lastFlag_succ_eq (T) hT v)
    change b.val = m
    have hAr : (T).arity v = m+1 := hC
    omega
  have hA' : Fin.cast hA ((T).recoveryFlagIndex hT ⟨v,a⟩) = (L).first 0 := by
    rw [centerFlagIndex hm hφ a,hFirst]
  have hB' : Fin.cast hA ((T).recoveryFlagIndex hT ⟨v,b⟩) = (L).first (Fin.last m) := by
    rw [centerFlagIndex hm hφ b,hLast]
  change finiteCoordinate ((T).domain v) a +
      (finiteCoordinate ds' j - finiteCoordinate ds' ((T).recoveryFlagIndex hT ⟨v,a⟩)) /
        ((finiteCoordinate ds' ((T).recoveryFlagIndex hT ⟨v,b⟩) -
          finiteCoordinate ds' ((T).recoveryFlagIndex hT ⟨v,a⟩)) / inputWidth ((T).domain v) (arity_pos hT v)) = _
  rw [center_coordinate hm hφ a,hFirst,typedParent_coordinate hm hφ,
    typedParent_coordinate hm hφ,typedParent_coordinate hm hφ,hA',hB',centralWidth hm hφ]
  rfl

private theorem first_lt_last_anchor :
    (L).first 0 < (L).first (Fin.last m) :=
  (L).first_strictMono (by change 0 < m; omega)

theorem centerPulledCoordinate_tendsto {j : Fin (T).sewnArity} (i : Fin (m+1))
    (hj : π (Fin.cast hA j).succ = i.succ) :
    Tendsto (fun k ↦ (T).recoveryPulledCoordinate hT (typedParent hm hφ k) v j)
      atTop (𝓝 (finiteCoordinate d i)) := by
  have H := ComponentCalibration.coordinate_tendsto_of_finite_cluster hm hφ
    (first_lt_last_anchor hm hφ)
    (cluster_firstFiniteClusterIndex _ _ (0 : Fin (m+1)))
    (cluster_firstFiniteClusterIndex _ _ (Fin.last m)) (Fin.cast hA j) i hj
  exact H.congr (fun k ↦ (centerPulledCoordinate hm hφ k j).symm)

theorem centerPulledCoordinate_escapes {j : Fin (T).sewnArity}
    (hj : π (Fin.cast hA j).succ = 0) :
    (Fin.cast hA j < (L).first 0 →
      Tendsto (fun k ↦ (T).recoveryPulledCoordinate hT (typedParent hm hφ k) v j) atTop atBot) ∧
    ((L).first (Fin.last m) < Fin.cast hA j →
      Tendsto (fun k ↦ (T).recoveryPulledCoordinate hT (typedParent hm hφ k) v j) atTop atTop) := by
  have H := ComponentCalibration.coordinate_escapes_of_output_cluster hm hφ
    (first_lt_last_anchor hm hφ)
    (cluster_firstFiniteClusterIndex _ _ (0 : Fin (m+1)))
    (cluster_firstFiniteClusterIndex _ _ (Fin.last m)) (Fin.cast hA j) hj
  exact ⟨fun h ↦ (H.1 h).congr (fun k ↦ (centerPulledCoordinate hm hφ k j).symm),
    fun h ↦ (H.2 h).congr (fun k ↦ (centerPulledCoordinate hm hφ k j).symm)⟩

/-- The observed body converges in its actual domain topology. -/
theorem recoveryObservedBody_tendsto :
    Tendsto (fun k ↦ (T).recoveryBodyDomains hT (typedParent hm hφ k) v)
      atTop (𝓝 ((T).domain v)) := by
  apply (T).recoveryBodyDomain_tendsto_of_localCoordinates hT
  intro i
  rw [center_coordinate hm hφ i]
  apply centerPulledCoordinate_tendsto hm hφ
  rw [centerFlagIndex hm hφ i]
  exact cluster_firstFiniteClusterIndex _ _ (Fin.cast hC i)

end JainFirst.NativeInterface.V2.SingleComponentRecovery
