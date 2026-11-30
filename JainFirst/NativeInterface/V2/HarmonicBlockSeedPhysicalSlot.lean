module

public import JainFirst.Floer.ConsecutiveBlockSeedFamilyAction
public import JainFirst.NativeInterface.V2.HarmonicBlockResidualEnds
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
import all JainFirst.Floer.V4.PolygonCharts.AffineEndClip

/-! The genuine transported seed covector in the original two cylindrical
directions. Clipping along a full unseeded collar retains its exact value. -/

public noncomputable section

open Complex Function Set
open JainFirst.Floer

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {M Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

@[expose] def harmonicBlockSeedPhysicalSlot (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
    (κ : ℕ → ℂ → M → Y →L[ℝ] (ℂ →L[ℝ] ℝ)) (partner : Bool)
    (q : (Fin (n - 2) → ℝ) × ℂ) (x : M) : Y →L[ℝ] ℝ :=
  let A := harmonicNormalizedSource hn d₀
  blockSeedFamilyParameterCLM κ (A.domain q.1) (A.discTransport q.1 q.2) x
    (harmonicPhysicalDirection hn d₀ δ partner q)

variable (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  (κ : ℕ → ℂ → M → Y →L[ℝ] (ℂ →L[ℝ] ℝ)) (partner : Bool) (p : Fin (n - 2) → ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ

theorem harmonicBlockSeedPhysicalSlot_zero_on_chart (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i=0))) (x : M) :
    harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,((R).chart i).toFun q) x = 0 := by
  have h₀ (j : ℕ) (a : Y) :
      blockSeedHamiltonian j (fun z y ↦ κ j z y a) ((A).domain p)
        ((A).discTransport p (((R).chart i).toFun q)) x = 0 :=
    blockSeedHamiltonian_zero_on_transported_harmonicChart hn d₀ j _ p i hq x
  apply ContinuousLinearMap.ext
  intro a
  simp only [harmonicBlockSeedPhysicalSlot,blockSeedFamilyParameterCLM_apply,blockSeedFamilyHamiltonian,
    h₀,Finset.sum_const_zero,zero_apply]

theorem harmonicBlockSeedPhysicalSlot_clipped_eq {w : ℂ} (hw : w ∈ d₀.val.surface) (x : M) :
    harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,(R).clippedSource 0 w) x =
      harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,w) x := by
  by_cases h : ∃ i : Fin (n+1), AffineEndRadii.endLengthExceeds (decide (i=0)) 0 ((R).chartCoordinate i w).1
  · obtain ⟨i,hi⟩ := h
    let q := (R).chartCoordinate i w
    let q' := (collarLengthClip (decide (i=0)) 0 q.1,q.2)
    have hqClosed := (R).chartCoordinate_mem_closedStrip i hw
    have hq : q ∈ endHalfStrip (decide (i=0)) := AffineEndRadii.endHalfStrip_of_endLengthExceeds le_rfl hqClosed hi
    have hq' : q' ∈ endHalfStrip (decide (i=0)) := AffineEndRadii.clipped_mem_endHalfStrip le_rfl hqClosed hi
    rw [(R).clippedSource_eq_chart 0 le_rfl i hw hi,
      harmonicBlockSeedPhysicalSlot_zero_on_chart hn d₀ δ κ partner p i hq' x]
    exact ((congrArg (fun z ↦ harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,z) x)
      ((R).chart_chartCoordinate i hw)).symm.trans
        (harmonicBlockSeedPhysicalSlot_zero_on_chart hn d₀ δ κ partner p i hq x)).symm
  · rw [(R).clippedSource_eq_self_of_no_deep 0 hw (not_exists.1 h)]

theorem harmonicBlockSeedPhysicalSlot_eq_native {w : ℂ} (hw : w ∈ d₀.val.surface) (x : M) :
    harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,w) x =
      blockSeedFamilyParameterCLM κ ((A).domain p) ((A).discTransport p w) x
        (if partner then Complex.I * polygonSourceDirection (Sₐ) d₀.val ((A).discTransport p) w
          else polygonSourceDirection (Sₐ) d₀.val ((A).discTransport p) w) := by
  unfold harmonicBlockSeedPhysicalSlot harmonicPhysicalDirection
  rw [harmonicTransportedFrame_first hn d₀ δ p hw]

end JainFirst.NativeInterface.V2
