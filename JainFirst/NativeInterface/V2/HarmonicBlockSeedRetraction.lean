module

public import JainFirst.NativeInterface.V2.HarmonicBlockSeedPhysicalSlot

/-! Extending a compactly supported physical coefficient through a genuine
target retraction preserves the complete original covector. -/

public noncomputable section

open Function Set
open JainFirst.Floer

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {M Raw Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

@[expose] def harmonicBlockSeedRetractionSlot (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
    (κ : ℕ → ℂ → M → Y →L[ℝ] (ℂ →L[ℝ] ℝ)) (retract : Raw → M)
    (partner : Bool) (q : ((Fin (n - 2) → ℝ) × ℂ) × Raw) : Y →L[ℝ] ℝ := by
  classical
  exact if q.1.2 ∈ openDisc then harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner q.1 (retract q.2) else 0

variable (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  (κ : ℕ → ℂ → M → Y →L[ℝ] (ℂ →L[ℝ] ℝ))
  (retract : Raw → M) (incl : M → Raw) (hInv : LeftInverse retract incl)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "B" => (Fin (n - 2) → ℝ)

include hInv in
theorem harmonicBlockSeedRetractionSlot_eq_physical
    (partner : Bool) (p : B) (w : ℂ) (x : M)
    (hOff : w ∉ openDisc → harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,w) x = 0) :
    harmonicBlockSeedRetractionSlot hn d₀ δ κ retract partner ((p,w),incl x) =
      harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,w) x := by
  unfold harmonicBlockSeedRetractionSlot
  by_cases h : w ∈ openDisc
  · simp [h, hInv x]
  · simp [h, hOff h]

include hInv in
theorem harmonicBlockSeedRetractionSlot_clipped_eq_native
    (partner : Bool) (p : B) {w : ℂ} (hw : w ∈ d₀.val.surface) (x : M)
    (hOff : (R).clippedSource 0 w ∉ openDisc →
      harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner (p,(R).clippedSource 0 w) x = 0) :
    harmonicBlockSeedRetractionSlot hn d₀ δ κ retract partner ((p,(R).clippedSource 0 w),incl x) =
      blockSeedFamilyParameterCLM κ ((A).domain p) ((A).discTransport p w) x
        (if partner then Complex.I * polygonSourceDirection (S) d₀.val ((A).discTransport p) w
          else polygonSourceDirection (S) d₀.val ((A).discTransport p) w) := by
  rw [harmonicBlockSeedRetractionSlot_eq_physical hn d₀ δ κ retract incl hInv partner p _ x hOff,
    harmonicBlockSeedPhysicalSlot_clipped_eq hn d₀ δ κ partner p hw,
    harmonicBlockSeedPhysicalSlot_eq_native hn d₀ δ κ partner p hw]

end JainFirst.NativeInterface.V2
