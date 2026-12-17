module

public import JainFirst.Pairwise.TrineHeightGluingConvergence

/-!
# Nonstationarity of the actual physical gluing corrections

Two distinct values of the original left strip remain separated after
the prescribed translation. Uniform physical convergence gives this
separation for every sufficiently long-neck correction packet. Thus any
smooth-strip recovery of the exact corrected map is nonstationary.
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

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ

/-- A fixed pair of longitudinal positions and a fixed transverse time
from the original left strip yield a positive physical separation for
every sufficiently long-neck corrected map after translation. -/
theorem TrineHeightGluingInverseFamily.exists_eventually_physicalMap_separation
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∃ (s₀ s₁ : ℝ) (t : ChordInterval) (c : ℝ), 0 < c ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
        c < dist (C.physicalMap (stripParameter (s₀-ℓ),t))
          (C.physicalMap (stripParameter (s₁-ℓ),t)) := by
  obtain ⟨s₀,s₁,t,hDistinct⟩ := L.nonstationary
  let a := L.representative.map (stripParameter s₀,t)
  let b := L.representative.map (stripParameter s₁,t)
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hDistinct
  have hε : 0 < d/4 := div_pos hd (by norm_num)
  refine ⟨s₀,s₁,t,d/2,half_pos hd,?_⟩
  filter_upwards [I.eventually_shifted_physical_displacement hδ hRate hε
    (max |s₀| |s₁|)] with ℓ hShift C
  let p₀ := C.physicalMap (stripParameter (s₀-ℓ),t)
  let p₁ := C.physicalMap (stripParameter (s₁-ℓ),t)
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have h₀ : dist p₀ a < d/4 := by
    have h := (hShift C (s₀,t.val)
      (show (s₀,t.val) ∈ Floer.closedStrip from t.property) (le_max_left _ _)).1
    simpa only [stripMap, Prod.mk_sub_mk, sub_zero, ht, p₀, a] using h
  have h₁ : dist p₁ b < d/4 := by
    have h := (hShift C (s₁,t.val)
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
theorem TrineHeightGluingInverseFamily.eventually_physicalMap_nonstationary
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      ∃ (s₀ s₁ : ℝ) (t : ChordInterval),
        C.physicalMap (stripParameter s₀,t) ≠ C.physicalMap (stripParameter s₁,t) := by
  obtain ⟨s₀,s₁,t,c,hc,hSeparation⟩ :=
    I.exists_eventually_physicalMap_separation hδ hRate (K := K) (ρ := ρ)
  filter_upwards [hSeparation] with ℓ hℓ C
  exact ⟨s₀-ℓ,s₁-ℓ,t,dist_pos.mp (hc.trans (hℓ C))⟩

/-- Every exact smooth-strip recovery of an actual sufficiently
long-neck corrected map is nonstationary. No index or isolation
assertion is used or inferred. -/
theorem TrineHeightGluingInverseFamily.eventually_recovery_nonstationary
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      ∀ g : Strip D input output, g.map = C.physicalMap → g.Nonstationary := by
  filter_upwards [I.eventually_physicalMap_nonstationary hδ hRate (K := K) (ρ := ρ)]
    with ℓ hℓ C g hg
  obtain ⟨s₀,s₁,t,hDistinct⟩ := hℓ C
  refine ⟨s₀,s₁,t,?_⟩
  simpa only [hg] using hDistinct

end JainFirst.Pairwise.TrineAmbient
