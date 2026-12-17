module

public import JainFirst.NativeInterface.V2.AffineBodyAnchors
public import JainFirst.NativeInterface.V2.AffineBodyParent
public import JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Sequences

/-!
The fully sewn parents vary continuously jointly with the body coordinates
and the positive sewing coordinates, with their actual arity transport.
-/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def castDomainArity {n m : ℕ} (h : n = m) (d : Domain n) : Domain m := h ▸ d

private theorem castDomainArity_continuous {n m : ℕ} (h : n = m) :
    Continuous (castDomainArity h) := by
  cases h
  exact continuous_id

private theorem heq_castDomainArity {n m : ℕ} (h : n = m) (d : Domain n) :
    HEq d (castDomainArity h d) := by
  cases h
  rfl

private theorem rootDomain_heq {U V : DomainTree O} (h : U = V) :
    HEq (U.domain 0) (V.domain 0) := by
  cases h
  rfl

/-- Sequential continuity at every positive parameter of the actual
assembled parents, including variation of every original component. -/
theorem affineBodyPositiveDomain_tendsto (T : DomainTree O) (hT : T.Valid)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (p : SewingParameters T.edges T.bodyCount)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : SewingPositive p) (hlim : Tendsto seq atTop (𝓝 p)) :
    Tendsto (fun k ↦ T.affineBodyPositiveDomain hT (seq k) (hseq k)) atTop
      (𝓝 (T.affineBodyPositiveDomain hT p hp)) := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let W := (U.affineContract hU p (fun e ↦ (hp e).le)).contraction.tree
  let ds (k : ℕ) := T.bodyDomains hT (seq k).2
  have hd (v : Fin (T.edges + 1)) : Tendsto (fun k ↦ ds k v) atTop (𝓝 (U.domain v)) :=
    ((T.bodyDomains_continuous hT v).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hlim))
  have hq (e : Fin T.edges) : Tendsto (fun k ↦ (seq k).1 e) atTop (𝓝 (p.1 e)) :=
    ((continuous_apply e).comp continuous_fst).continuousAt.tendsto.comp hlim
  obtain ⟨es, hTree, hEs⟩ := affineBounded_positive_family T.edges U hU ds hd
    (fun k ↦ (seq k).1) p.1 hseq hp hq le_rfl
  let hAr := (affineContract_positive_root_arity U hU p hp).trans (withComponentDomains_sewnArity T d)
  let F := castDomainArity hAr
  have hLimF : Tendsto (fun k ↦ F (es k 0)) atTop (𝓝 (F (W.domain 0))) :=
    (castDomainArity_continuous hAr).continuousAt.tendsto.comp (hEs 0)
  have hD : HEq (W.domain 0) (T.affineBodyPositiveDomain hT p hp) :=
    (affineParentDomain_heq U hU p hp).trans (affineBodyPositiveDomain_heq T hT p hp)
  have hTarget : F (W.domain 0) = T.affineBodyPositiveDomain hT p hp :=
    eq_of_heq ((heq_castDomainArity hAr (W.domain 0)).symm.trans hD)
  rw [hTarget] at hLimF
  apply hLimF.congr
  intro k
  let V := T.withComponentDomains (ds k)
  let hV := withComponentDomains_valid hT (ds k)
  let Wk := (V.affineContract hV (seq k) (fun e ↦ (hseq k e).le)).contraction.tree
  have hWk : Wk = W.withComponentDomains (es k) := hTree k
  have h₁ : HEq (Wk.domain 0) (es k 0) := rootDomain_heq hWk
  have h₂ : HEq (Wk.domain 0) (T.affineBodyPositiveDomain hT (seq k) (hseq k)) :=
    (affineParentDomain_heq V hV (seq k) (hseq k)).trans
      (affineBodyPositiveDomain_heq T hT (seq k) (hseq k))
  exact eq_of_heq ((heq_castDomainArity hAr (es k 0)).symm.trans (h₁.symm.trans h₂))

/-- The total moving parent family is continuous on its positive stratum. -/
theorem affineBodyParentDomain_continuousOn_positive (T : DomainTree O) (hT : T.Valid) :
    ContinuousOn (T.affineBodyParentDomain hT) {p | SewingPositive p} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_seqContinuous.mpr
  intro seq p hlim
  let s (k : ℕ) := (seq k).val
  have hs (k : ℕ) : SewingPositive (s k) := (seq k).property
  have hp : SewingPositive p.val := p.property
  have h : Tendsto s atTop (𝓝 p.val) := continuous_subtype_val.continuousAt.tendsto.comp hlim
  have hActual := affineBodyPositiveDomain_tendsto T hT s p.val hs hp h
  change Tendsto (fun k ↦ T.affineBodyParentDomain hT (s k)) atTop (𝓝 (T.affineBodyParentDomain hT p.val))
  rw [affineBodyParentDomain_positive T hT p.val hp]
  exact hActual.congr fun k ↦ (affineBodyParentDomain_positive T hT (s k) (hs k)).symm

end JainFirst.NativeInterface.V2.DomainTree

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

/-- The actual three-anchor normalization is continuous in the marked
polygon on the whole stable interior. -/
theorem continuous_stableNormalizedDomain {n : ℕ} (hn : 2 ≤ n) :
    Continuous (stableNormalizedDomain hn : Domain n → NormalizedDomain n) := by
  let N (d : Domain n) := (stableNormalizedDomain hn d).val
  have hAngle : Continuous (fun d : Domain n ↦ d.angle) := continuous_induced_dom
  have hsource (i : Fin (n + 1)) (hi : i ≠ 0) : Continuous (fun d : Domain n ↦ sourceCoordinate d i) := by
    apply continuous_iff_continuousAt.mpr
    intro d
    let f (e : Domain n) : ℝ := e.angle i - e.angle 0
    have hd : Continuous f := ((continuous_apply i).comp hAngle).sub ((continuous_apply 0).comp hAngle)
    have hc : ContinuousAt boundaryCayleyCoordinate (f d) :=
      (contDiffAt_boundaryCayleyCoordinate (angleDifference_mem d i hi)).continuousAt
    exact hc.comp (f := f) (hd.continuousAt (x := d))
  have hfirst : firstInput hn ≠ 0 := by simp [firstInput, Fin.ext_iff]
  have hlast : Fin.last n ≠ 0 := by simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
  have hs : Continuous (fun d : Domain n ↦ triangleGaugeScale (frameTriangle hn d) normalizedTriangle) := by
    exact continuous_const.div ((hsource (Fin.last n) hlast).sub (hsource (firstInput hn) hfirst))
      (fun d ↦ (sub_pos.mpr (triangleCayleyCoordinate_lt (frameTriangle hn d))).ne')
  have ho : Continuous (fun d : Domain n ↦ triangleGaugeShift (frameTriangle hn d) normalizedTriangle) :=
    continuous_const.sub (hs.mul (hsource (firstInput hn) hfirst))
  have hN : Continuous N := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · change Continuous (fun d : Domain n ↦ normalizedAngle hn d i)
      simp only [normalizedAngle, ite_eq_left hi]
      exact continuous_const
    · change Continuous (fun d : Domain n ↦ normalizedAngle hn d i)
      simp only [normalizedAngle, ite_eq_right hi]
      exact contDiff_boundaryCayleyAngle.continuous.comp ((hs.mul (hsource i hi)).add ho)
  exact hN.subtype_mk (fun d ↦ (stableNormalizedDomain hn d).property)

end JainFirst.NativeInterface.V2
