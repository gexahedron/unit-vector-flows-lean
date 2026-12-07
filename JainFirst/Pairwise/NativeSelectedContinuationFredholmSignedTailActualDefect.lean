module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedTailFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmAngularDefect

/-! Derive the two compact-patching error estimates from the actual full
coefficient/trace end jets. The physical potential is not itself assumed
small. The reference has the *same* true nonzero potential, and its
difference from the actual potential is small. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem SignedContinuationTimeEndFrame.covariantDefect_of_actualPotential
    {positive : Bool} {a r : ℝ} {P : Planes} {J : Point → Endo}
    (F : SignedContinuationTimeEndFrame positive a r P J) (S : Point → Endo)
    (hJ : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J z‖ ≤ L)
    (hS : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ L)
    (hZ : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖F.potential z‖ ≤ L)
    {A : ℝ} (hA : 0 ≤ A)
    (hDiff : ∀ z ∈ ({z | F.depth < signedStripTailLength (!positive) z} ∩ openStrip),
      ‖S z - F.potential z‖ ≤ A * Real.exp (-r * |z.1|)) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ ({z | F.depth < signedStripTailLength (!positive) z} ∩ openStrip),
      ‖stripFibreCRCorrection F.intoModel F.principal S F.potential z‖ ≤ B * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection F.outOfModel J F.potential S z‖ ≤ B * Real.exp (-r * |z.1|) := by
  obtain ⟨C,hC,hNear⟩ := F.nearIdentity
  obtain ⟨dJ,hdJ,hJ⟩ := hJ
  obtain ⟨dS,hdS,hS⟩ := hS
  obtain ⟨dZ,hdZ,hZ⟩ := hZ
  obtain ⟨dP,hdP,hP⟩ := F.principalBound
  let M := max (max dJ dP) (max dS dZ)
  have hM : 0 ≤ M := hdJ.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨A+(1+3*M)*C,by positivity,?_⟩
  intro z hz
  have H := hNear z hz
  have hs' : ‖S z‖ ≤ M := (hS z hz.2).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hz' : ‖F.potential z‖ ≤ M := (hZ z hz.2).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hj' : ‖J z‖ ≤ M := (hJ z hz.2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hp' : ‖F.principal z‖ ≤ M := (hP z hz.2).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hDiff' : ‖F.potential z - S z‖ ≤ A * Real.exp (-r * |z.1|) := by
    rw [norm_sub_rev]
    exact hDiff z hz
  exact ⟨norm_angularCRCorrection_le_exp _ _ _ _ _ hM hC hA hp' hs' hz' H.1 hDiff',
    norm_angularCRCorrection_le_exp _ _ _ _ _ hM hC hA hj' hz' hs' H.2 (hDiff z hz)⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
