module

public import JainFirst.NativeInterface.V2.AffineTreeParent
public import JainFirst.NativeInterface.V2.NormalizedRepresentativeGeometry
import all JainFirst.NativeInterface.V2.NormalizedRepresentativeGeometry
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The body parameters of a stable tree are the product of the genuine
normalized moduli coordinates of its vertices. The fixed inverse
normalizers place these moving domains in the given representatives.
-/

open scoped BigOperators ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- Move the normalized body coordinates while using the given domain's
fixed representative frame. -/
def componentBodyChart : {n : ℕ} → (d : Domain n) → (h : 2 ≤ n) → (Fin (n - 2) → ℝ) → Domain n
  | 0, _, h, _ => False.elim (by omega)
  | 1, _, h, _ => False.elim (by omega)
  | k + 2, d, _, t => representativeDomain d (normalizedDomainFromCoordinates (k := k) t)

/-- The body parameters of the given representative itself. -/
def componentBodyCenter : {n : ℕ} → (d : Domain n) → (h : 2 ≤ n) → (Fin (n - 2) → ℝ)
  | 0, _, h => False.elim (by omega)
  | 1, _, h => False.elim (by omega)
  | k + 2, d, h => normalizedDomainCoordinates (stableNormalizedDomain h d)

theorem componentBodyChart_center {n : ℕ} (d : Domain n) (h : 2 ≤ n) :
    componentBodyChart d h (componentBodyCenter d h) = d := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      change representativeDomain d (normalizedDomainFromCoordinates
        (normalizedDomainCoordinates (stableNormalizedDomain h d))) = d
      rw [normalizedCoordinates_right_inv]
      exact representativeDomain_self d

theorem componentBodyChart_injective {n : ℕ} (d : Domain n) (h : 2 ≤ n) :
    Function.Injective (componentBodyChart d h) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      intro x y hxy
      apply (normalizedDomainHomeomorph k).injective
      apply Subtype.ext
      apply domain_eq_of_angles
      funext i
      apply (anchoredAngle_strictMono (stableNormalizer h d).symm (d.angle 0)).injective
      exact congrArg (fun e : Domain (k + 2) ↦ e.angle i) hxy

theorem componentBodyChart_angle_contDiff {n : ℕ} (d : Domain n) (h : 2 ≤ n) :
    ContDiff ℝ ∞ (fun t ↦ (componentBodyChart d h t).angle) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      let C := normalizedRepresentativeSewingPatch (fun _ ↦ ()) (fun _ ↦ ()) d ∅
      let b (t : Fin k → ℝ) : SewingParameters 0 k := (fun _ ↦ 0, t)
      have hb : ContDiff ℝ ∞ b := contDiff_const.prodMk contDiff_id
      have hC : ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle) :=
        normalizedRepresentativeSewingPatch_componentAngle_contDiff _ _ _ _
      change ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ (representativeDomain d (normalizedDomainFromCoordinates t)).angle)
      simpa only [Function.comp_def, b, C, normalizedRepresentativeSewingPatch,
        normalizedInteriorChart_apply] using hC.comp hb

namespace DomainTree

variable {O : Type}

/-- The number of parameters on the product of the component moduli spaces. -/
def bodyCount (T : DomainTree O) : ℕ := ∑ v, (T.arity v - 2)

theorem edges_add_bodyCount (T : DomainTree O) (hT : T.Valid) :
    T.edges + T.bodyCount = T.sewnArity - 2 := by
  have hSum : (∑ v, (T.arity v - 2)) + ∑ _v : Fin (T.edges + 1), 2 = ∑ v, T.arity v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hT.1 v)
  have hc : (∑ _v : Fin (T.edges + 1), (2 : ℕ)) = 2 * (T.edges + 1) := by
    simp [Nat.mul_comm]
  rw [hc] at hSum
  unfold bodyCount sewnArity
  omega

/-- Flatten the component variables into the single body coordinate block. -/
def bodyIndex (T : DomainTree O) : (Σ v : Fin (T.edges + 1), Fin (T.arity v - 2)) ≃ Fin T.bodyCount :=
  Fintype.equivFinOfCardEq (by simp only [bodyCount, Fintype.card_sigma, Fintype.card_fin])

/-- The actual moving representative at every vertex of a fixed labelled tree. -/
def bodyDomains (T : DomainTree O) (hT : T.Valid) (u : Fin T.bodyCount → ℝ)
    (v : Fin (T.edges + 1)) : Domain (T.arity v) :=
  componentBodyChart (T.domain v) (hT.1 v) (fun i ↦ u (T.bodyIndex ⟨v, i⟩))

def bodyCenter (T : DomainTree O) (hT : T.Valid) (j : Fin T.bodyCount) : ℝ :=
  let x := T.bodyIndex.symm j
  componentBodyCenter (T.domain x.1) (hT.1 x.1) x.2

theorem bodyDomains_center (T : DomainTree O) (hT : T.Valid) :
    T.bodyDomains hT (T.bodyCenter hT) = T.domain := by
  funext v
  have h : (fun i ↦ T.bodyCenter hT (T.bodyIndex ⟨v, i⟩)) = componentBodyCenter (T.domain v) (hT.1 v) := by
    funext i
    exact congrArg (fun x : Σ w, Fin (T.arity w - 2) ↦ componentBodyCenter (T.domain x.1) (hT.1 x.1) x.2)
      (T.bodyIndex.symm_apply_apply ⟨v, i⟩)
  rw [bodyDomains, h]
  exact componentBodyChart_center (T.domain v) (hT.1 v)

theorem bodyDomains_injective (T : DomainTree O) (hT : T.Valid) :
    Function.Injective (T.bodyDomains hT) := by
  intro x y h
  funext j
  obtain ⟨⟨v, i⟩, rfl⟩ := T.bodyIndex.surjective j
  exact congrFun (componentBodyChart_injective (T.domain v) (hT.1 v) (congrFun h v)) i

theorem bodyDomains_angle_contDiff (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    ContDiff ℝ ∞ (fun u ↦ (T.bodyDomains hT u v).angle) :=
  (componentBodyChart_angle_contDiff (T.domain v) (hT.1 v)).comp
    (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin T.bodyCount ↦ ℝ) (T.bodyIndex ⟨v, i⟩))

/-- The labelled stable tree with its bodies moved to these parameters. -/
def bodyTree (T : DomainTree O) (hT : T.Valid) (u : Fin T.bodyCount → ℝ) : DomainTree O :=
  T.withComponentDomains (T.bodyDomains hT u)

theorem bodyTree_valid (T : DomainTree O) (hT : T.Valid) (u : Fin T.bodyCount → ℝ) :
    (T.bodyTree hT u).Valid := hT

theorem bodyTree_center (T : DomainTree O) (hT : T.Valid) : T.bodyTree hT (T.bodyCenter hT) = T := by
  rw [bodyTree, bodyDomains_center]
  cases T
  rfl

end DomainTree

end JainFirst.NativeInterface.V2
