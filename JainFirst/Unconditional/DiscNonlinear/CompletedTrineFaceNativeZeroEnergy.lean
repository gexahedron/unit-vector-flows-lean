module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCentreLongitudinalEnergy
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceBackground
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralAmbientTube
public import JainFirst.NativePairedCompletedZeroEnergyReadout
public import JainFirst.Analysis.DirectionalDerivativeLpEqOn
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-! Finite actual energy at the same fixed local-S chart, after weak-to-
smooth recovery. The weighted state supplies the needed L² derivative;
the centre's finite velocity is that of the true inserted preglue. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue Pairwise.TrineAmbient JainFirst.Analysis
open JainFirst.NativePairedCompletedZero
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Pt).restrict Floer.openStrip)
local notation "ds" => ((1,0) : Pt)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {side : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators side) → ℤ} {δ : ℝ}

/-- At fixed ε, the physical velocity of the genuine corrected tube map
is square-integrable, with its original volume and original weight. -/
theorem trine_face_native_corrected_longitudinal_memLp_two
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x side maslov)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε)))
    {planes : Bool → ℝ → Submodule ℝ E₃}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube (preglue b node hε) T)
    (hMap : S.map 0 = preglue b node hε)
    (hδ : 0 < δ)
    (u : StripW1p δ planes 4)
    (hu : u ∈ S.region)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue u : Pt → E₃) Floer.closedStrip) :
    MemLp (fun w ↦ fderiv ℝ (trineSpatialInclusion ∘ stripMap (S.map u)) w ds) 2 ν := by
  let f := preglue b node hε
  let Λ := trineSpatialResidualAmbient f
  let χ := trineSpatialResidualFeatureMap f T
  let ξ : Pt → E₃ := S.fullBoundedValue u
  let K := range (trineSpatialFeatures f T)
  let Ω : Set Pt := Floer.openStrip
  have ho : IsOpen Ω := isOpen_Ioo.preimage continuous_snd
  have hK : IsCompact K := isCompact_range (trineSpatialFeatures f T).continuous
  have hRange : MapsTo χ Ω K := fun q _ ↦
    mem_range_self (stripParameter q.1,chordParameter q.2)
  have hχ : ContDiffOn ℝ 1 χ Ω :=
    ((contDiffOn_trineSpatialResidualFeatureMap f T (preglue_smooth b node hε)).of_le
      (by simp)).mono (fun _ h ↦ Ioo_subset_Icc_self h)
  have hξi : ContDiffOn ℝ 1 ξ Ω := (hξ.of_le (by simp)).mono (fun _ h ↦ Ioo_subset_Icc_self h)
  have hVal (z : Pt) (_ : z ∈ Ω) : ‖ξ z‖ ≤ S.radius := by
    have hz : ξ z ∈ ball 0 S.radius := by
      dsimp only [ξ]
      rw [S.fullBoundedValue_apply]
      exact S.value_ball hu _
    exact (mem_ball_zero_iff.mp hz).le
  obtain ⟨bg,hJet,_⟩ := exists_completedTrineFaceJetBackground hεL hπ b node hε T
  have hBg (z : Pt) (hz : z ∈ Ω) : ‖fderiv ℝ χ z ds‖ ≤ ‖bg‖ := by
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    have hj : (bg z).2.1 = fderivWithin ℝ χ Floer.closedStrip z ds :=
      congrArg (fun a : TrineSpatialJetFeatures ↦ a.2.1) (hJet z (Ioo_subset_Icc_self hz))
    rw [← hj]
    exact (le_max_left ‖(bg z).2.1‖ ‖(bg z).2.2‖).trans
      ((le_max_right ‖(bg z).1‖ ‖(bg z).2‖).trans (bg.norm_coe_le_norm z))
  have hN (z : Pt) (hz : z ∈ Ω) : Floer.closedStrip ∈ 𝓝 z := stripClosed_mem_nhds hz
  have hCentre : MemLp (fun z ↦ fderiv ℝ (fun w ↦ Λ (χ w,0)) z ds) 2 ν :=
    memLp_fderiv_apply_of_eqOn_neighbourhood ho.measurableSet hN
      (trineSpatial_literal_ambient_centre f T S hTube hMap).symm ds
      (trine_face_preglue_ambient_longitudinal_memLp_two hεL hπ b node hε)
  obtain ⟨hξL2,hξsL2⟩ := completed_value_and_velocity_memLp_two S hδ u hξ
  have hL2 := memLp_reference_subtracted_velocity_two Λ (contDiff_trineSpatialResidualAmbient f)
    χ ξ ho hχ hξi hK hRange S.radius_pos.le (norm_nonneg bg) hVal hBg hCentre hξL2 hξsL2
  exact memLp_fderiv_apply_of_eqOn_neighbourhood ho.measurableSet hN
    (trineSpatial_literal_ambient_state f T S hTube u hu) ds hL2

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_corrected_longitudinal_memLp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_corrected_longitudinal_memLp_two
