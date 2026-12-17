module

public import JainFirst.NativeInterface.V2.SingleComponentHarmonicScales
public import JainFirst.NativeInterface.V2.AffineCompressedRecoveryTarget
public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
import all JainFirst.NativeInterface.V2.SingleComponentHarmonicScales
import all JainFirst.NativeInterface.V2.AffineCompressedRecoveryTarget
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence

/-! Lift the measured physical parameters to the chosen harmonic
coordinates. Both signs and the literal normalized parent are retained. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.SingleComponentRecovery

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
  {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "L" => (layout hm hφ)
local notation "T" => (tree hm hφ)
local notation "v" => ComponentBlockLayout.center (layout hm hφ)
local notation "hT" => (valid hm hφ)
local notation "hA" => (parentArity hm hφ)
local notation "P" => (typedParent hm hφ)

private theorem cast_mem_normalized {a b : ℕ} (e : a = b) (u : Domain b) :
    cast (congrArg Domain e.symm) u ∈ NormalizedDomain a ↔ u ∈ NormalizedDomain b := by
  cases e
  rfl

theorem typedParent_mem_normalized (hds : ∀ k, ds k ∈ NormalizedDomain (n+1)) (k : ℕ) :
    P k ∈ NormalizedDomain (T).sewnArity :=
  (cast_mem_normalized hA (ds k)).mpr (hds k)

def measuredPhysicalParameters (k : ℕ) : SewingParameters (T).edges (T).bodyCount :=
  (T).recoveryParameters hT (P k)

def measuredCenteredParameters (k : ℕ) : SewingParameters (T).edges (T).bodyCount :=
  ((T).affineHarmonicBodyCompressionChart hT).symm (measuredPhysicalParameters hm hφ k)

theorem measuredPhysicalParameters_body (k : ℕ) :
    (measuredPhysicalParameters hm hφ k).2 = (T).recoveryBodyCoordinates hT (P k) := by
  unfold measuredPhysicalParameters recoveryParameters
  rfl

theorem measured_parameters_eventually (hds : ∀ k, ds k ∈ NormalizedDomain (n+1)) :
    ∀ᶠ k in atTop,
      let q := measuredPhysicalParameters hm hφ k
      let p := measuredCenteredParameters hm hφ k
      SewingPositive p ∧ SewingPositive q ∧
      (T).affineHarmonicBodyCompressedParameters hT p = q ∧
      ((T).affineNormalizedBodyParent hT q).val = P k ∧
      (∀ e, (T).recoverySewingScale hT (P k) e < 1/4) := by
  let R := (T).affineHarmonicBodyEndRadii hT
  let C := (T).affineHarmonicBodyCompressionChart hT
  have hE (e : Fin (T).edges) : ∀ᶠ k in atTop,
      (T).recoverySewingScale hT (P k) e /
        (T).affineBodyCompressionWith hT R ((T).recoveryBodyCoordinates hT (P k)) e < 1/4 :=
    (recoveryScale_div_compression_tendsto hm hφ e).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [eventually_all.2 hE] with k hk
  obtain ⟨hs,hImg⟩ := (T).recoveryParameters_mem_compressionTarget hT R
    ((T).affineHarmonicBodyEndRadii_input_contDiff hT) ((T).affineHarmonicBodyEndRadii_output_contDiff hT)
    (P k) hk
  let q := measuredPhysicalParameters hm hφ k
  let p := measuredCenteredParameters hm hφ k
  have hq : SewingPositive q := (T).recoveryParameters_positive hT (P k) hs
  have hC : (T).affineHarmonicBodyCompressedParameters hT p = q :=
    ((T).affineBodyCompressionChartWith_apply hT R
      ((T).affineHarmonicBodyEndRadii_input_contDiff hT) ((T).affineHarmonicBodyEndRadii_output_contDiff hT)
      p).symm.trans (C.right_inv hImg)
  have hp : SewingPositive p := by
    intro e
    apply ((T).affineBodyCompressedParametersWith_pos_iff hT R p e).mp
    change 0 < ((T).affineHarmonicBodyCompressedParameters hT p).1 e
    rw [hC]
    exact hq e
  exact ⟨hp,hq,hC,(T).affineNormalizedBodyParent_recovery hT (P k)
    (typedParent_mem_normalized hm hφ hds k) hs,hs⟩

/-- The patch represents the recovered observed body in the one domain
topology needed by the single-component clause. -/
theorem measured_componentDomain_tendsto (hds : ∀ k, ds k ∈ NormalizedDomain (n+1)) :
    Tendsto (fun k ↦ ((T).affineNormalizedCenteredSewingPatch hT v).componentDomain
      (measuredCenteredParameters hm hφ k)) atTop (𝓝 ((T).domain v)) := by
  apply (recoveryObservedBody_tendsto hm hφ).congr'
  filter_upwards [measured_parameters_eventually hm hφ hds] with k hk
  let p := measuredCenteredParameters hm hφ k
  let q := measuredPhysicalParameters hm hφ k
  have hB : (T).affineHarmonicBodyCompressedParameters hT p = q := hk.2.2.1
  have hU : p.2 = (T).recoveryBodyCoordinates hT (P k) :=
    (((T).affineBodyCompressedParametersWith_body hT ((T).affineHarmonicBodyEndRadii hT) p).symm.trans
      (congrArg Prod.snd hB)).trans (measuredPhysicalParameters_body hm hφ k)
  change (T).recoveryBodyDomains hT (P k) v = (T).bodyDomains hT p.2 v
  rw [hU,bodyDomains_recoveryBodyCoordinates]

end JainFirst.NativeInterface.V2.SingleComponentRecovery
