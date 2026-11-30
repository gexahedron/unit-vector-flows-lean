module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
public import JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineBodyCoordinates
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineCompressedBodyParameters
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.NativeInterface.Coherence

/-! Recentering within a fixed marked frame gives the same moving bodies
and the same actual harmonic parents at every positive parameter. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

open DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem componentBodyChart_recenter {n : ℕ} (d : Domain n) (hn : 2 ≤ n)
    (u t : Fin (n-2) → ℝ) :
    componentBodyChart (componentBodyChart d hn u) hn t = componentBodyChart d hn t := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      apply domain_eq_of_angles
      funext i
      let p := (normalizedDomainFromCoordinates (k := k) t).val
      change anchoredAngle (stableNormalizer hn (componentBodyChart d hn u)).symm
        ((componentBodyChart d hn u).angle 0) (p.angle i) =
        anchoredAngle (stableNormalizer hn d).symm (d.angle 0) (p.angle i)
      rw [stableNormalizer_componentBodyChart,componentBodyChart_angle_anchor d hn u 0 (Or.inl rfl)]

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

/-- The body coordinates reconstruct all domains in the prescribed
simultaneous marked frame. -/
private theorem bodyDomains_recovers_frames (d : ∀ v, Domain (T.arity v))
    (hD : ∀ v i, (T.domain v).angle (frameIndex (hT.1 v) i) =
      (d v).angle (frameIndex (hT.1 v) i)) :
    T.bodyDomains hT (T.bodyCoordinates hT d) = d := by
  funext v
  have hCoords : (fun i ↦ T.bodyCoordinates hT d (T.bodyIndex ⟨v,i⟩)) =
      componentBodyCenter (d v) (hT.1 v) := by
    funext i
    exact congrArg
      (fun x : Σ v, Fin (T.arity v - 2) ↦ componentBodyCenter (d x.1) (hT.1 x.1) x.2)
      (T.bodyIndex.symm_apply_apply ⟨v,i⟩)
  rw [bodyDomains,hCoords]
  exact componentBodyChart_recovers_frame (hT.1 v) _ _ (hD v)

theorem bodyDomains_recovers_normalized (d : ∀ v, Domain (T.arity v))
    (hTn : ∀ v, T.domain v ∈ NormalizedDomain (T.arity v))
    (hd : ∀ v, d v ∈ NormalizedDomain (T.arity v)) :
    T.bodyDomains hT (T.bodyCoordinates hT d) = d := by
  apply T.bodyDomains_recovers_frames hT d
  intro v i
  fin_cases i
  · exact (hTn v).1.trans (hd v).1.symm
  · exact ((hTn v).2.2 _ rfl).trans ((hd v).2.2 _ rfl).symm
  · exact (hTn v).2.1.trans (hd v).2.1.symm

private theorem bodyTree_bodyDomains (u t : Fin T.bodyCount → ℝ) :
    (T.bodyTree hT u).bodyDomains (T.bodyTree_valid hT u) t = T.bodyDomains hT t := by
  funext v
  change componentBodyChart
      (componentBodyChart (T.domain v) (hT.1 v) (fun i ↦ u (T.bodyIndex ⟨v,i⟩)))
      (hT.1 v) (fun i ↦ t (T.bodyIndex ⟨v,i⟩)) = _
  exact componentBodyChart_recenter _ _ _ _

private theorem bodyTree_withComponents (u : Fin T.bodyCount → ℝ)
    (d : ∀ v, Domain (T.arity v)) :
    (T.bodyTree hT u).withComponentDomains d = T.withComponentDomains d := by
  cases T
  rfl

private theorem sameHarmonicCompressionFraction (u t : Fin T.bodyCount → ℝ) (e : Fin T.edges) :
    let U := T.bodyTree hT u
    let hU := T.bodyTree_valid hT u
    U.affineBodyCompressionWith hU (U.affineHarmonicBodyEndRadii hU) t e =
      T.affineBodyCompressionWith hT (T.affineHarmonicBodyEndRadii hT) t e := by
  let R (d : ∀ v, Domain (T.arity v)) (v : Fin (T.edges+1)) :=
    harmonicAffineEndRadii (d v) (hT.1 v)
  let w (d : ∀ v, Domain (T.arity v)) := inputWidth (d e.succ) ((by decide : 1 ≤ 2).trans (hT.1 e.succ))
  let g (d : ∀ v, Domain (T.arity v)) := inputGap (d (T.parent e)) (T.slot e)
  let a (d : ∀ v, Domain (T.arity v)) := ((R d (T.parent e)).input (T.slot e)) * w d
  let b (d : ∀ v, Domain (T.arity v)) := g d * (R d e.succ).output
  let F (d : ∀ v, Domain (T.arity v)) := a d / (a d + b d)
  exact congrArg F (T.bodyTree_bodyDomains hT u t)

private theorem bodyTree_harmonicCompressedParameters (u : Fin T.bodyCount → ℝ)
    (p : SewingParameters T.edges T.bodyCount) :
    (T.bodyTree hT u).affineHarmonicBodyCompressedParameters (T.bodyTree_valid hT u) p =
      T.affineHarmonicBodyCompressedParameters hT p :=
  congrArg (fun a : Fin T.edges → ℝ ↦ compressAffineSewingParameters a p)
    (funext fun e ↦ T.sameHarmonicCompressionFraction hT u p.2 e)

private theorem affineParentDomain_heq_of_tree_eq {O : Type} {A B : DomainTree O} (e : A = B)
    (hA : A.Valid) (hB : B.Valid) {b : ℕ}
    (p : SewingParameters A.edges b) (q : SewingParameters B.edges b) (hq : HEq p q)
    (hp : SewingPositive p) (hQ : SewingPositive q) :
    HEq (A.affineParentDomain hA p hp) (B.affineParentDomain hB q hQ) := by
  subst B
  cases hq
  rfl

private theorem bodyTree_affineBodyPositiveDomain (u : Fin T.bodyCount → ℝ)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    (T.bodyTree hT u).affineBodyPositiveDomain (T.bodyTree_valid hT u) p hp =
      T.affineBodyPositiveDomain hT p hp := by
  let U := T.bodyTree hT u
  let d := T.bodyDomains hT p.2
  let d' := U.bodyDomains (T.bodyTree_valid hT u) p.2
  let F (ds : ∀ v, Domain (T.arity v)) : Domain T.sewnArity :=
    withComponentDomains_sewnArity T ds ▸
      (T.withComponentDomains ds).affineParentDomain (withComponentDomains_valid hT ds) p hp
  have hD : d' = d := T.bodyTree_bodyDomains hT u p.2
  change U.affineBodyPositiveDomain (T.bodyTree_valid hT u) p hp = F d
  refine Eq.trans ?_ (congrArg F hD)
  have hTree : U.withComponentDomains d' = T.withComponentDomains d' :=
    T.bodyTree_withComponents hT u d'
  have h := affineParentDomain_heq_of_tree_eq hTree
    (withComponentDomains_valid (T.bodyTree_valid hT u) d') (withComponentDomains_valid hT d')
    p p HEq.rfl hp hp
  have hBody := affineBodyPositiveDomain_heq U (T.bodyTree_valid hT u) p hp
  exact eq_of_heq (hBody.symm.trans (h.trans (heq_domain_cast (withComponentDomains_sewnArity T d') _)))

/-- In the actual harmonic family a different center in the same body
frame gives identical normalized positive parents, without changing parameters. -/
private theorem bodyTree_affineNormalizedCenteredSewingPatch_parent (u : Fin T.bodyCount → ℝ)
    (v : Fin (T.edges+1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    ((T.bodyTree hT u).affineNormalizedCenteredSewingPatch (T.bodyTree_valid hT u) v).parentDomain p =
      (T.affineNormalizedCenteredSewingPatch hT v).parentDomain p := by
  let U := T.bodyTree hT u
  let hU := T.bodyTree_valid hT u
  let q := T.affineHarmonicBodyCompressedParameters hT p
  have hq : SewingPositive q :=
    T.affineBodyCompressedParametersWith_positive hT (T.affineHarmonicBodyEndRadii hT) p hp
  rw [U.affineNormalizedCenteredSewingPatch_parent hU, T.affineNormalizedCenteredSewingPatch_parent hT]
  have hQ : U.affineHarmonicBodyCompressedParameters hU p = q :=
    T.bodyTree_harmonicCompressedParameters hT u p
  rw [hQ,affineNormalizedBodyParent_positive U hU q hq,affineNormalizedBodyParent_positive T hT q hq]
  exact congrArg (fun d : Domain T.sewnArity ↦ (stableNormalizedDomain (T.sewnArity_stable hT) d).val)
    (T.bodyTree_affineBodyPositiveDomain hT u q hq)

private theorem bodyTree_bodyCenter (u : Fin T.bodyCount → ℝ) :
    (T.bodyTree hT u).bodyCenter (T.bodyTree_valid hT u) = u := by
  change T.bodyCoordinates hT (T.bodyDomains hT u) = u
  exact T.bodyCoordinates_bodyDomains hT u

/-- A center represented in another instance of the same marked body
frame is exactly its zero-seam chart point. -/
theorem centeredParameter_heq_of_recenter (u : Fin T.bodyCount → ℝ)
    (U : DomainTree O) (hU : U.Valid) (h : U = T.bodyTree hT u) :
    HEq ((fun _ : Fin U.edges ↦ (0 : ℝ)),U.bodyCenter hU)
      ((fun _ : Fin T.edges ↦ (0 : ℝ)),u) := by
  subst U
  rw [T.bodyTree_bodyCenter hT u]
  rfl

/-- Positive normalized parent fields agree at the same sewing
coordinates in different centers of the same marked body frame. -/
theorem centeredParent_heq_of_recenter (u : Fin T.bodyCount → ℝ)
    (U : DomainTree O) (hU : U.Valid) (h : U = T.bodyTree hT u)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)
    (p' : SewingParameters U.edges U.bodyCount) (he : HEq p' p) :
    HEq ((U.affineNormalizedCenteredSewingPatch hU 0).parentDomain p')
      ((T.affineNormalizedCenteredSewingPatch hT 0).parentDomain p) := by
  subst U
  have hP : p' = p := eq_of_heq he
  subst p'
  exact heq_of_eq (T.bodyTree_affineNormalizedCenteredSewingPatch_parent hT u 0 p hp)

end DomainTree
end JainFirst.NativeInterface.V2
