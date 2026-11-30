module

public import JainFirst.NativeInterface.V2.SingleComponentSelectedParameters
public import JainFirst.NativeInterface.V2.SingleComponentGaugeReadback
public import JainFirst.NativeInterface.V2.SingleComponentCompactCuts
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredScales
import all JainFirst.NativeInterface.V2.SingleComponentHarmonicScales
import all JainFirst.NativeInterface.V2.SingleComponentSelectedParameters
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredCuts
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredParentGuard
import all JainFirst.NativeInterface.V2.AffineNormalizedPathEmbed
import all JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.Coherence

/-! Every fixed compact portion of the singly observed source is recovered
inside the selected actual harmonic cut, with its exact calibrated gauge. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.SingleComponentRecovery

open Floer DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
  {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "L" => (layout hm hφ)
local notation "T" => (tree hm hφ)
local notation "v" => ComponentBlockLayout.center (layout hm hφ)
local notation "hT" => (valid hm hφ)
local notation "hA" => (parentArity hm hφ)
local notation "hC" => (centerArity hm hφ)
local notation "P" => (typedParent hm hφ)
local notation "q" => (measuredPhysicalParameters hm hφ)
local notation "p" => (measuredCenteredParameters hm hφ)
local notation "R" => affineHarmonicBodyEndRadii (tree hm hφ) (valid hm hφ)

private theorem measured_body_outputCoordinate (k : ℕ) (w : Fin ((T).edges+1)) (z : ℂ) :
    outputHalfPlaneCoordinate ((T).bodyDomains hT (q k).2 w) z =
      outputHalfPlaneCoordinate ((T).domain w) z := by
  rw [measuredPhysicalParameters_body hm hφ k,bodyDomains_recoveryBodyCoordinates]
  have hOut : ((T).recoveryBodyDomains hT (P k) w).puncture 0 = ((T).domain w).puncture 0 := rfl
  simp only [outputHalfPlaneCoordinate,outputFrame_toFun_eq,hOut]

private theorem measured_body_finiteCoordinate (k : ℕ) (w : Fin ((T).edges+1)) (i : Fin ((T).arity w)) :
    finiteCoordinate ((T).bodyDomains hT (q k).2 w) i =
      (T).recoveryLocalCoordinate hT (P k) w i := by
  rw [measuredPhysicalParameters_body hm hφ k,bodyDomains_recoveryBodyCoordinates,recoveryBody_finiteCoordinate]

private theorem measured_body_dilation (k : ℕ) (e : Fin (T).edges)
    (hs : ∀ f, (T).recoverySewingScale hT (P k) f < 1/4) :
    let bodies := (T).bodyDomains hT (q k).2
    let U := (T).withComponentDomains bodies
    let hU := withComponentDomains_valid hT bodies
    U.edgeDilation hU (q k).1 e = (T).recoveryEdgeDilation hT (P k) e := by
  dsimp only
  rw [measuredPhysicalParameters_body hm hφ k,bodyDomains_recoveryBodyCoordinates]
  exact recovery_actualDilation (T) hT (P k) hs e

private theorem observed_localCoordinate_for_parent
    (e : Fin (T).edges) (he : (T).parent e = v) :
    Tendsto (fun k ↦ (T).recoveryLocalCoordinate hT (P k) ((T).parent e) ((T).slot e))
      atTop (𝓝 (finiteCoordinate ((T).domain ((T).parent e)) ((T).slot e))) := by
  let i := Fin.cast (congrArg (T).arity he) ((T).slot e)
  have hEq : finiteCoordinate ((T).domain ((T).parent e)) ((T).slot e) =
      finiteCoordinate ((T).domain v) i := finiteCoordinate_eq_of_heq
        (congrArg (T).arity he) (dependent_apply_heq (T).domain he) rfl
  rw [hEq]
  exact (recoveryObservedCoordinate_tendsto hm hφ i).congr (fun k ↦
    (localCoordinate_of_vertex_eq hm hφ he ((T).slot e) k).symm)

private theorem measured_compact_tests (hds : ∀ k, ds k ∈ NormalizedDomain (n+1))
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ ((T).domain v).surface) :
    ∀ᶠ k in atTop, ∀ z ∈ K, (T).normalizedCenteredPhysicalTests hT R v (q k) z := by
  let δ (e : Fin (T).edges) (k : ℕ) := (T).recoveryEdgeDilation hT (P k) e
  let a (e : Fin (T).edges) := (T).firstFiniteCoordinate hT e.succ
  let M (e : Fin (T).edges) := 2 * inputWidth ((T).domain e.succ) (arity_pos hT e.succ)
  let c (e : Fin (T).edges) (k : ℕ) := (T).recoveryLocalCoordinate hT (P k) ((T).parent e) ((T).slot e)
  have hIn (e : Fin (T).edges) : ∀ᶠ k in atTop, ∀ z ∈ K, e.succ = v →
      δ e k * ‖outputHalfPlaneCoordinate ((T).domain e.succ) z - (a e : ℂ)‖ <
        recoveredRadius hm hφ e k := by
    by_cases he : e.succ = v
    · have hS : K ⊆ ((T).domain e.succ).surface := by rwa [he]
      exact (compact_eventually_incoming_cut ((T).domain e.succ) (a e) hK hS (δ e) _
        (fun k ↦ (edgeDilation_pos hm hφ e k).le) (recoveredRadius_pos hm hφ e)
        (recoveryDilation_div_recoveredRadius_tendsto hm hφ e)).mono fun _ hk z hz _ ↦ hk z hz
    · exact Eventually.of_forall fun _ _ _ hf ↦ (he hf).elim
  have hOut (e : Fin (T).edges) : ∀ᶠ k in atTop, ∀ z ∈ K, (T).parent e = v →
      δ e k * M e < ‖outputHalfPlaneCoordinate ((T).domain ((T).parent e)) z - (c e k : ℂ)‖ := by
    by_cases he : (T).parent e = v
    · have hS : K ⊆ ((T).domain ((T).parent e)).surface := by rwa [he]
      have hδ : Tendsto (fun k ↦ δ e k * M e) atTop (𝓝 0) := by
        simpa only [zero_mul] using (recoveryDilation_tendsto hm hφ e).mul_const (M e)
      exact (compact_eventually_outgoing_cut ((T).domain ((T).parent e)) ((T).slot e)
        hK hS (c e) (fun k ↦ δ e k * M e) (observed_localCoordinate_for_parent hm hφ e he)
        hδ).mono fun _ hk z hz _ ↦ hk z hz
    · exact Eventually.of_forall fun _ _ _ hf ↦ (he hf).elim
  filter_upwards [eventually_all.2 hIn,eventually_all.2 hOut,measured_parameters_eventually hm hφ hds]
    with k hi ho hk z hz
  let bodies := (T).bodyDomains hT (q k).2
  let U := (T).withComponentDomains bodies
  let hU := withComponentDomains_valid hT bodies
  have hs := hk.2.2.2.2
  constructor
  · intro e he
    change U.edgeDilation hU (q k).1 e * ‖outputHalfPlaneCoordinate (bodies e.succ) z -
      (finiteCoordinate (bodies e.succ) (U.affineFirstInput hU e.succ) : ℂ)‖ <
      U.affineEdgeOuterRadius hU (R (q k).2) e
    have hFirst : finiteCoordinate (bodies e.succ) (U.affineFirstInput hU e.succ) = a e := by
      rw [measured_body_finiteCoordinate hm hφ]
      exact recoveryLocalCoordinate_first (T) hT (P k) e.succ
    rw [measured_body_dilation hm hφ k e hs,measured_body_outputCoordinate hm hφ k e.succ z,hFirst]
    have hRad : U.affineEdgeOuterRadius hU (R (q k).2) e = recoveredRadius hm hφ e k := by
      exact congrArg (fun u : Fin (T).bodyCount → ℝ ↦
        (R u ((T).parent e)).input ((T).slot e)) (measuredPhysicalParameters_body hm hφ k)
    rw [hRad]
    exact hi e z hz he
  · intro e he
    change U.edgeDilation hU (q k).1 e * (R (q k).2 e.succ).output <
      ‖outputHalfPlaneCoordinate (bodies ((T).parent e)) z -
        (finiteCoordinate (bodies ((T).parent e)) ((T).slot e) : ℂ)‖
    have hM : (R (q k).2 e.succ).output = M e := by
      rw [measuredPhysicalParameters_body hm hφ k]
      exact recoveredHarmonicOutputWidth hm hφ e.succ k
    rw [measured_body_dilation hm hφ k e hs,measured_body_outputCoordinate hm hφ,
      measured_body_finiteCoordinate hm hφ,hM]
    exact ho e z hz he

/-- The one observed component's entire prescribed compact set belongs to
the actual signed harmonic patch on a tail, with the exact calibrated rescaling. -/
theorem measured_compact_region (hds : ∀ k, ds k ∈ NormalizedDomain (n+1))
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ K,
      (p k,z) ∈ ((T).affineNormalizedCenteredSewingPatch hT v).region ∧
      ((T).affineNormalizedCenteredSewingPatch hT v).embed (p k) z =
        (calibratedGauge hm hφ k).toFun z := by
  let C := (T).affineNormalizedCenteredSewingPatch hT v
  have hS : ((T).domain v).surface = d.surface :=
    TwoEdgeCorner.surface_eq_of_heq_domains hC (centerDomain_heq hm hφ)
  have hKS' : K ⊆ ((T).domain v).surface := by rwa [hS]
  have hBody := eventually_subset_surface_of_domain_tendsto
    (recoveryObservedBody_tendsto hm hφ) hK hKS'
  have hPar := eventually_mapsTo_parentSurface_of_pulledPunctures ds d
    (calibratedGauge hm hφ) π (calibratedGauge_puncture_tendsto hm hφ) hK hKS
  filter_upwards [measured_parameters_eventually hm hφ hds,measured_compact_tests hm hφ hds hK hKS',hBody,hPar]
    with k hk ht hb hy z hz
  obtain ⟨hp,hq,hComp,hParent,hs⟩ := hk
  have hzB : z ∈ ((T).bodyDomains hT (q k).2 v).surface := by
    rw [measuredPhysicalParameters_body hm hφ k,bodyDomains_recoveryBodyCoordinates]
    exact hb hz
  have hψ := affineGauge_eqOn_calibratedGauge hm hφ k (q k) hq hParent
  have hΨ := hψ (hKS hz).1
  let body (u : SewingParameters (T).edges (T).bodyCount) := (T).bodyDomains hT u.2
  have hRaw : (T).rawNormalizedPathEmbed hT body Prod.fst v (q k) z =
      (calibratedGauge hm hφ k).toFun z :=
    ((T).rawNormalizedPathEmbed_positive hT v (q k) hq hzB).trans hΨ
  have hY : (T).rawNormalizedPathEmbed hT body Prod.fst v (q k) z ∈
      ((T).affineNormalizedBodyParent hT (q k)).val.surface := by
    rw [hRaw,hParent,TwoEdgeCorner.surface_eq_of_heq_domains hA (typedParent_heq hm hφ k)]
    exact hy hz
  have hReg : (q k,z) ∈ (T).normalizedCenteredPhysicalRegion hT R v :=
    ⟨((T).normalizedCenteredBaseRegion_positive hT v (q k) hq z).mpr ⟨hzB,hY⟩,ht z hz⟩
  constructor
  · change ((T).affineHarmonicBodyCompressedParameters hT (p k),z) ∈
      (T).normalizedCenteredPhysicalRegion hT R v
    rwa [hComp]
  · change (T).rawNormalizedPathEmbed hT body Prod.fst v
      ((T).affineHarmonicBodyCompressedParameters hT (p k)) z = _
    rwa [hComp]

end JainFirst.NativeInterface.V2.SingleComponentRecovery
