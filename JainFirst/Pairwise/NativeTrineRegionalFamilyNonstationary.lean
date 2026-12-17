module

public import JainFirst.Pairwise.NativeTrineRegionalFamilyValues
public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery

/-!
# Nonstationarity of arbitrary small regional-zero recoveries

The fixed nonstationary left representative has two separated physical
values. The original translated regional zeros keep that separation under
any common decaying norm bound. The threshold is uniform over all such
zeros, independently of inverse choice, index or isolation of the recovery.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "Point" => ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Regional" ℓ:max => TrineRegionalZeroData L R ψ B I ℓ

/-- A fixed pair of longitudinal positions and a fixed transverse time
from the original left strip yield a positive physical separation for
every sufficiently long-neck corrected map after translation. -/
theorem TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_separation
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0)) :
    ∃ (s₀ s₁ : ℝ) (t : ChordInterval) (c : ℝ), 0 < c ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
        c < dist (C.physicalMap (stripParameter (s₀-ℓ),t))
          (C.physicalMap (stripParameter (s₁-ℓ),t)) := by
  obtain ⟨s₀,s₁,t,hDistinct⟩ := L.nonstationary
  let a := L.representative.map (stripParameter s₀,t)
  let b := L.representative.map (stripParameter s₁,t)
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hDistinct
  have hε : 0 < d/4 := div_pos hd (by norm_num)
  refine ⟨s₀,s₁,t,d/2,half_pos hd,?_⟩
  filter_upwards [I.eventually_regionalZero_shifted_displacement hδ hBound hε
    (max |s₀| |s₁|)] with ℓ hShift C hNorm
  let p₀ := C.physicalMap (stripParameter (s₀-ℓ),t)
  let p₁ := C.physicalMap (stripParameter (s₁-ℓ),t)
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have h₀ : dist p₀ a < d/4 := by
    have h := (hShift C hNorm (s₀,t.val)
      (show (s₀,t.val) ∈ Floer.closedStrip from t.property) (le_max_left _ _)).1
    simpa only [stripMap, Prod.mk_sub_mk, sub_zero, ht, p₀, a] using h
  have h₁ : dist p₁ b < d/4 := by
    have h := (hShift C hNorm (s₁,t.val)
      (show (s₁,t.val) ∈ Floer.closedStrip from t.property) (le_max_right _ _)).1
    simpa only [stripMap, Prod.mk_sub_mk, sub_zero, ht, p₁, b] using h
  have hBridge : d ≤ dist p₀ a + dist p₀ p₁ + dist p₁ b := by
    calc
      d = dist a b := rfl
      _ ≤ dist a p₀ + dist p₀ b := dist_triangle _ _ _
      _ ≤ dist a p₀ + (dist p₀ p₁ + dist p₁ b) :=
        add_le_add (le_rfl : dist a p₀ ≤ dist a p₀) (dist_triangle p₀ p₁ b)
      _ = dist p₀ a + dist p₀ p₁ + dist p₁ b := by
        rw [dist_comm a p₀, add_assoc]
  change d/2 < dist p₀ p₁
  linarith only [hBridge,h₀,h₁]

/-- The literal completed physical map is nonconstant in the
longitudinal variable at one transverse time. This holds for every
correction packet, without choosing a family continuous in the neck. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_physicalMap_nonstationary
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
      ∃ (s₀ s₁ : ℝ) (t : ChordInterval),
        C.physicalMap (stripParameter s₀,t) ≠ C.physicalMap (stripParameter s₁,t) := by
  obtain ⟨s₀,s₁,t,c,hc,hSeparation⟩ :=
    I.exists_eventually_regionalZero_physicalMap_separation hδ hBound
  filter_upwards [hSeparation] with ℓ hℓ C hNorm
  exact ⟨s₀-ℓ,s₁-ℓ,t,dist_pos.mp (hc.trans (hℓ C hNorm))⟩

/-- Every exact smooth-strip recovery of an actual sufficiently
long-neck corrected map is nonstationary. No index or isolation
assertion is used or inferred. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_recovery_nonstationary
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
      ∀ g : Strip D input output, g.map = C.physicalMap → g.Nonstationary := by
  filter_upwards [I.eventually_regionalZero_physicalMap_nonstationary hδ hBound]
    with ℓ hℓ C hNorm g hg
  obtain ⟨s₀,s₁,t,hDistinct⟩ := hℓ C hNorm
  refine ⟨s₀,s₁,t,?_⟩
  simpa only [hg] using hDistinct

/-- Actual recovery is already constructed for every supplied regional
zero. At one later neck it is nonstationary, uniformly over all zeros
satisfying the same decaying envelope. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_nativeStrip_nonstationary
    (hδ : 0 < δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
      (C.nativeStrip hδ).Nonstationary := by
  filter_upwards [I.eventually_regionalZero_recovery_nonstationary hδ.le hBound]
    with ℓ hℓ C hNorm
  exact hℓ C hNorm (C.nativeStrip hδ) rfl

end JainFirst.Pairwise.TrineAmbient
