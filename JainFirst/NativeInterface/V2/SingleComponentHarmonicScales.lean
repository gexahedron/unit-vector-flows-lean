module

public import JainFirst.NativeInterface.V2.SingleComponentRecoveredScales
public import JainFirst.NativeInterface.V2.SingleComponentHarmonicAperture
public import JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredScales
import all JainFirst.NativeInterface.V2.SingleComponentCompressionEstimates
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineCompressedBodyParameters
import all JainFirst.Floer.V4.Coherence

/-! The observed-component measurements eventually lie in the range of the
selected harmonic moving compression. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.SingleComponentRecovery

open Floer DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
  {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "T" => (tree hm hφ)
local notation "hT" => (valid hm hφ)
local notation "P" => (typedParent hm hφ)

def recoveredRadius (e : Fin (T).edges) (k : ℕ) : ℝ :=
  ((T).affineHarmonicBodyEndRadii hT ((T).recoveryBodyCoordinates hT (P k)) ((T).parent e)).input ((T).slot e)

theorem recoveredRadius_pos (e : Fin (T).edges) (k : ℕ) : 0 < recoveredRadius hm hφ e k :=
  ((T).affineHarmonicBodyEndRadii hT ((T).recoveryBodyCoordinates hT (P k)) ((T).parent e)).input_pos ((T).slot e)

theorem recoveryDilation_div_recoveredRadius_tendsto (e : Fin (T).edges) :
    Tendsto (fun k ↦ (T).recoveryEdgeDilation hT (P k) e / recoveredRadius hm hφ e k)
      atTop (𝓝 0) := by
  let w := (T).parent e
  let x (k : ℕ) := (T).recoveryBodyDomains hT (P k) w
  let δ (k : ℕ) := (T).recoveryEdgeDilation hT (P k) e
  have hGap (j : Fin ((T).arity w)) (hj : j ≠ (T).slot e) :
      Tendsto (fun k ↦ δ k / (finiteCoordinate (x k) ((T).slot e) -
        finiteCoordinate (x k) j)) atTop (𝓝 0) := by
    apply (recoveryDilation_div_incidentGap_tendsto hm hφ e j hj).congr
    intro k
    change _ = δ k / (finiteCoordinate ((T).recoveryBodyDomains hT (P k) w) ((T).slot e) -
      finiteCoordinate ((T).recoveryBodyDomains hT (P k) w) j)
    rw [recoveryBody_finiteCoordinate,recoveryBody_finiteCoordinate]
  apply (tendsto_div_harmonicAffineEndRadius ((hT).1 w) x ((T).slot e) δ
    (edgeDilation_pos hm hφ e) hGap).congr
  intro k
  have hs : (harmonicAffineEndRadii (x k) ((hT).1 w)).input ((T).slot e) =
      recoveredRadius hm hφ e k := by
    have hBody := congrFun (bodyDomains_recoveryBodyCoordinates (T) hT (P k)) w
    exact congrArg (fun d' : Domain ((T).arity w) ↦
      (harmonicAffineEndRadii d' ((hT).1 w)).input ((T).slot e)) hBody.symm
  rw [hs]

theorem recoveredHarmonicOutputWidth (v : Fin ((T).edges+1)) (k : ℕ) :
    ((T).affineHarmonicBodyEndRadii hT ((T).recoveryBodyCoordinates hT (P k)) v).output =
      2 * inputWidth ((T).domain v) ((by decide : (1 : ℕ) ≤ 2).trans ((hT).1 v)) := by
  unfold affineHarmonicBodyEndRadii
  rw [harmonicAffineEndRadii_output,bodyDomains_recoveryBodyCoordinates,recoveryBody_width]

private theorem recoveredCompressionFraction (e : Fin (T).edges) (k : ℕ) :
    (T).affineBodyCompressionWith hT ((T).affineHarmonicBodyEndRadii hT)
        ((T).recoveryBodyCoordinates hT (P k)) e =
      recoveredRadius hm hφ e k /
        (recoveredRadius hm hφ e k + 2 * (T).recoveryEdgeGap hT (P k) e) := by
  let u := (T).recoveryBodyCoordinates hT (P k)
  let ρ := recoveredRadius hm hφ e k
  let g := (T).recoveryEdgeGap hT (P k) e
  let W := inputWidth ((T).domain e.succ) (arity_pos hT e.succ)
  have hW : 0 < W := inputWidth_pos_of_stable _ ((hT).1 e.succ) _
  have hB : (T).affineBodyBaseInputWidth hT u e.succ = W := by
    unfold affineBodyBaseInputWidth
    rw [bodyDomains_recoveryBodyCoordinates,recoveryBody_width]
  have hG : (T).affineBodyInputGap hT u e = g := by
    unfold affineBodyInputGap
    rw [bodyDomains_recoveryBodyCoordinates,recoveryBody_gap]
  rw [(T).affineBodyCompressionWith_eq hT ((T).affineHarmonicBodyEndRadii hT) u e]
  dsimp only
  rw [hB,hG,recoveredHarmonicOutputWidth hm hφ e.succ k]
  change ρ*W/(ρ*W+g*(2*W)) = ρ/(ρ+2*g)
  rw [show ρ*W+g*(2*W) = (ρ+2*g)*W by ring]
  exact mul_div_mul_right _ _ hW.ne'

/-- Every measured scale is small relative to the actual harmonic
compression fraction on the recovered simultaneous bodies. -/
theorem recoveryScale_div_compression_tendsto (e : Fin (T).edges) :
    Tendsto (fun k ↦ (T).recoverySewingScale hT (P k) e /
      (T).affineBodyCompressionWith hT ((T).affineHarmonicBodyEndRadii hT)
        ((T).recoveryBodyCoordinates hT (P k)) e) atTop (𝓝 0) := by
  apply (recoveredScale_div_homogeneousCompression_tendsto
    (fun k ↦ (T).recoveryEdgeGap_pos hT (P k) e) (recoveredRadius_pos hm hφ e)
    (recoveryDilation_tendsto hm hφ e) (recoveryDilation_div_successorGap_tendsto hm hφ e)
    (recoveryDilation_div_recoveredRadius_tendsto hm hφ e)
    (recoveryEdgeGap_bounded hm hφ e) (recoveryChildFullWidth_bounded hm hφ e)).congr
  intro k
  rw [recoveredCompressionFraction hm hφ e k]
  rfl

end JainFirst.NativeInterface.V2.SingleComponentRecovery
