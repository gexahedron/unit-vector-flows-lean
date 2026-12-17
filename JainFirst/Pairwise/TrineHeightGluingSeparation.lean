module

public import JainFirst.Pairwise.TrineHeightGluingNonstationary

/-!
# Two separated nonstationary components in every long-neck correction

Both original representatives have fixed longitudinal witnesses of
nonstationarity. The actual physical convergence preserves both positive
separations simultaneously, with their centers diverging in opposite
directions. These witnesses are uniform over all correction packets.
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
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ

/-- The right original component also retains a fixed positive
longitudinal separation after its prescribed gluing translation. -/
theorem TrineHeightGluingInverseFamily.exists_eventually_physicalMap_right_separation
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∃ (s₀ s₁ : ℝ) (t : ChordInterval) (c : ℝ), 0 < c ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
        c < dist (C.physicalMap (stripParameter (s₀+ℓ),t))
          (C.physicalMap (stripParameter (s₁+ℓ),t)) := by
  obtain ⟨s₀,s₁,t,hDistinct⟩ := R.nonstationary
  let a := R.representative.map (stripParameter s₀,t)
  let b := R.representative.map (stripParameter s₁,t)
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hDistinct
  have hε : 0 < d/4 := div_pos hd (by norm_num)
  refine ⟨s₀,s₁,t,d/2,half_pos hd,?_⟩
  filter_upwards [I.eventually_shifted_physical_displacement hδ hRate hε
    (max |s₀| |s₁|)] with ℓ hShift C
  let p₀ := C.physicalMap (stripParameter (s₀+ℓ),t)
  let p₁ := C.physicalMap (stripParameter (s₁+ℓ),t)
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have h₀ : dist p₀ a < d/4 := by
    have h := (hShift C (s₀,t.val)
      (show (s₀,t.val) ∈ Floer.closedStrip from t.property) (le_max_left _ _)).2
    simpa only [stripMap, Prod.mk_add_mk, add_zero, ht, p₀, a] using h
  have h₁ : dist p₁ b < d/4 := by
    have h := (hShift C (s₁,t.val)
      (show (s₁,t.val) ∈ Floer.closedStrip from t.property) (le_max_right _ _)).2
    simpa only [stripMap, Prod.mk_add_mk, add_zero, ht, p₁, b] using h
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

/-- One positive separation works simultaneously for the fixed witness
pairs of both original components, for every sufficiently long-neck
correction packet. -/
theorem TrineHeightGluingInverseFamily.exists_eventually_physicalMap_two_separations
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∃ (s₀ s₁ r₀ r₁ : ℝ) (t₀ t₁ : ChordInterval) (c : ℝ), 0 < c ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
        c < dist (C.physicalMap (stripParameter (s₀-ℓ),t₀))
          (C.physicalMap (stripParameter (s₁-ℓ),t₀)) ∧
        c < dist (C.physicalMap (stripParameter (r₀+ℓ),t₁))
          (C.physicalMap (stripParameter (r₁+ℓ),t₁)) := by
  obtain ⟨s₀,s₁,t₀,c₀,hc₀,hLeft⟩ :=
    I.exists_eventually_physicalMap_separation hδ hRate (K := K) (ρ := ρ)
  obtain ⟨r₀,r₁,t₁,c₁,hc₁,hRight⟩ :=
    I.exists_eventually_physicalMap_right_separation hδ hRate (K := K) (ρ := ρ)
  refine ⟨s₀,s₁,r₀,r₁,t₀,t₁,min c₀ c₁,lt_min hc₀ hc₁,?_⟩
  filter_upwards [hLeft,hRight] with ℓ hL hR C
  exact ⟨(min_le_left _ _).trans_lt (hL C),(min_le_right _ _).trans_lt (hR C)⟩

end JainFirst.Pairwise.TrineAmbient
