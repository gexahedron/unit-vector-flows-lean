module

public import JainFirst.NativeInterface.V2.AffineCornerReadback
import all JainFirst.NativeInterface.V2.AffineCornerReadback
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
A common positive limit makes the relative inverse regular at each
corner. Its local marks and sewing scales match those of the actual
target corner by the uniqueness of the respective numerical limits.
-/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace AffineChartPair

variable {O : Type} (C : AffineChartPair O)

private theorem cast_parent_roundtrip {n m : ℕ} (h : n = m) (d : Domain n) (e : Domain m)
    (he : (show Domain m from h ▸ d) = e) : (show Domain n from h.symm ▸ e) = d := by
  subst m
  exact he.symm

theorem symm_parentAtTargetArity_eq (p : C.SourceParameter) (q : C.TargetParameter)
    (he : C.parentAtTargetArity p = (C.target.affineNormalizedBodyParent C.target_valid q).val) :
    C.symm.parentAtTargetArity q = (C.source.affineNormalizedBodyParent C.source_valid p).val :=
  cast_parent_roundtrip C.arity_eq _ _ he

/-- Every actual common positive-domain limit belongs to the signed
regularity region of the source-to-target transition. -/
theorem regular_of_shared_limit
    (p : C.SourceParameter) (q : C.TargetParameter) (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e)
    (ps : ℕ → C.SourceParameter) (qs : ℕ → C.TargetParameter)
    (hps : ∀ k, SewingPositive (ps k)) (hqs : ∀ k, SewingPositive (qs k))
    (hqP : ∀ k, C.parentAtTargetArity (ps k) = (C.target.affineNormalizedBodyParent C.target_valid (qs k)).val)
    (hplim : Tendsto ps atTop (𝓝 p)) (hqlim : Tendsto qs atTop (𝓝 q)) :
    C.Regular p := by
  have hw := C.sourceWidthsPositive_of_nonnegative p hp
  have hw' : C.symm.SourceWidthsPositive q := C.symm.sourceWidthsPositive_of_nonnegative q hq
  have hS : ∀ v, 0 < C.slope v p := by
    intro v
    let W (x : C.TargetParameter) := widthAtBody C.target C.target_valid v x
    have hW : Tendsto (fun k ↦ W (qs k)) atTop (𝓝 (W q)) := by
      have H := contDiffAt_movingAssembledWidth C.target C.target_valid
        (fun x : C.TargetParameter ↦ C.target.bodyDomains C.target_valid x.2) Prod.fst q
        (affineBody_angleFamily_smooth C.target C.target_valid)
        (sewingCoordinate_smooth C.target C.target.bodyCount) hw' v
      exact H.continuousAt.tendsto.comp hqlim
    have hO := (C.contDiffAt_outerSpan v p hw).continuousAt.tendsto.comp hplim
    have hB := (C.contDiffAt_slope v p hw).continuousAt.tendsto.comp hplim
    have H := hB.mul hW
    have hEq (k : ℕ) : C.slope v (ps k) * W (qs k) = C.outerSpan v (ps k) := by
      have h := C.target.affineNormalizedBodyParent_recover_width C.target_valid (qs k) (hqs k) v
      change C.target.recoveryFullWidth C.target_valid (C.target.affineNormalizedBodyParent C.target_valid (qs k)).val v =
        W (qs k) at h
      rw [← h, ← hqP k, C.relativeWidth_eq v (ps k) (hps k)]
      change C.slope v (ps k) * (C.outerSpan v (ps k) / C.slope v (ps k)) = C.outerSpan v (ps k)
      field_simp [(C.slope_pos_of_positive v (ps k) (hps k)).ne']
    have hLimit := tendsto_nhds_unique (H.congr hEq) hO
    have hPos : 0 < C.slope v p * W q := by
      rw [hLimit]
      exact C.outerSpan_pos v p hp
    exact pos_of_mul_pos_left hPos (hw' v).le
  have hX (v : Fin (C.target.edges+1)) (i : Fin (C.target.arity v)) :
      C.relativeLocalCoordinate v i p = finiteCoordinate (C.target.bodyDomains C.target_valid q.2 v) i := by
    have H := (C.contDiffAt_relativeLocalCoordinate v i p hw (hS v).ne').continuousAt.tendsto.comp hplim
    have hN := affineBody_finiteCoordinate_tendsto C.target C.target_valid qs q hqlim v i
    have hEq (k : ℕ) : finiteCoordinate (C.target.bodyDomains C.target_valid (qs k).2 v) i =
        C.relativeLocalCoordinate v i (ps k) := by
      rw [← C.target.affineNormalizedBodyParent_recover_local C.target_valid (qs k) (hqs k) v i,
        ← hqP k,C.relativeLocalCoordinate_eq v i (ps k) (hps k)]
    exact tendsto_nhds_unique H (hN.congr hEq)
  have hm (v : Fin (C.target.edges+1)) : StrictMono (fun i ↦ C.relativeLocalCoordinate v i p) := by
    intro i j h
    dsimp only
    rw [hX v i,hX v j]
    exact coordinate_strictMono _ h
  refine ⟨hw,hS,hm,?_⟩
  intro e
  have hg := (C.relativeGap_pos p e (hm _)).ne'
  have H := (C.contDiffAt_relativeSewingScale e p hw (fun v ↦ (hS v).ne') hg).continuousAt.tendsto.comp hplim
  have hQ : Tendsto (fun k ↦ oneNodeScale ((qs k).1 e)) atTop (𝓝 (oneNodeScale (q.1 e))) :=
    (contDiff_oneNodeScale.comp (sewingCoordinate_smooth C.target C.target.bodyCount e)).continuous.continuousAt.tendsto.comp hqlim
  have hEq (k : ℕ) : oneNodeScale ((qs k).1 e) = C.relativeSewingScale e (ps k) := by
    have h := (C.target.affineNormalizedBodyParent_recover_scales_bodies C.target_valid (qs k) (hqs k)).1 e
    rw [← h, ← hqP k, C.relativeSewingScale_eq e (ps k) (hps k)]
  rw [tendsto_nhds_unique H (hQ.congr hEq)]
  exact oneNodeScale_lt _

/-- The smooth extension takes the source shared corner to the target
shared corner itself. -/
theorem transition_eq_of_shared_limit
    (p : C.SourceParameter) (q : C.TargetParameter) (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e)
    (ps : ℕ → C.SourceParameter) (qs : ℕ → C.TargetParameter)
    (hps : ∀ k, SewingPositive (ps k)) (hqs : ∀ k, SewingPositive (qs k))
    (hParents : ∀ k, C.parentAtTargetArity (ps k) = (C.target.affineNormalizedBodyParent C.target_valid (qs k)).val)
    (hplim : Tendsto ps atTop (𝓝 p)) (hqlim : Tendsto qs atTop (𝓝 q)) :
    C.transition p = q := by
  have hR := C.regular_of_shared_limit p q hp hq ps qs hps hqs hParents hplim hqlim
  have hC := C.contDiffOn_transition.continuousOn.continuousAt (C.isOpen_regular.mem_nhds hR)
  exact tendsto_nhds_unique (hC.tendsto.comp hplim)
    (hqlim.congr (fun k ↦ (C.transition_eq_of_parent_eq (ps k) (qs k) (hps k) (hqs k) (hParents k)).symm))

end AffineChartPair

end JainFirst.NativeInterface.V2

