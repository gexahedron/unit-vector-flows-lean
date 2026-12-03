module

public import JainFirst.Pairwise.TrineSpatialSectionEndChart
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientEndJets
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.Pairwise.TrineSpatialSectionEndChart
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.NativeInterface.Ends
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-!
# Physical ambient jets at the actual constant trine chords

The native all-order end estimates control the actual three-sphere
inclusion, with the original exponential rate on the full closed width.
The readout is obtained from the genuine centered end chart and does not
assume separate ambient decay data.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "ι" => trineSpatialInclusion

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)

/-- True all-order native coordinate asymptotics imply all-order physical
ambient chord jets at the same rate, up to both strip edges. -/
theorem exists_trineSpatialAmbientChordJets_of_decay {γ : ℝ} (hγ : 0 < γ)
    (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct) (ha : ∀ out t, (if out then output else input).val t = a out) :
    ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) S (s, t)‖ ≤
        C * Real.exp (-γ * |s|) := by
  intro out k
  have hclosed : closedStrip = Set.prod (univ : Set ℝ) Width := by
    ext z
    simp [closedStrip, Set.prod]
  let x := a out
  let ψ := trineSpatialCenteredEndChart x
  have hxS : x ∈ (extChartAt I₃ x).source := mem_extChartAt_source _
  have hxψ : x ∈ ψ.source := by
    simpa only [ψ, trineSpatialCenteredEndChart_source] using hxS
  have hψ0 : ψ x = 0 := (trineSpatialCenteredEndChart_apply x x).trans (sub_self _)
  have hx : ∀ t ∈ Width, (if out then output else input).val (chordParameter t) ∈
      (extChartAt I₃ x).source := by
    intro t _
    rw [ha out (chordParameter t)]
    exact hxS
  have hK := hDecay out x Width isCompact_Icc (subset_refl _) hx
  let ξ := ψ ∘ stripMap u.map
  have heq : (fun z : Point ↦ extChartAt I₃ x (stripMap u.map z) -
      extChartAt I₃ x ((if out then output else input).val (chordParameter z.2))) = ξ := by
    funext z
    rw [ha out (chordParameter z.2)]
    exact (trineSpatialCenteredEndChart_apply x _).symm
  have hjets (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ j ξ S (s, t)‖ ≤ C * Real.exp (-γ * |s|) := by
    obtain ⟨C, R, hC, _, hR⟩ := hK j
    rw [heq] at hR
    have hcut : ∀ᶠ s in tail out, if out then s ≤ -R else R ≤ s := by
      cases out
      · exact eventually_ge_atTop R
      · exact eventually_le_atBot (-R)
    exact ⟨C, hC, hcut.mono fun s hs t ht ↦ (hR s t ht hs).2⟩
  have hlim : Tendsto (stripMap u.map) ((tail out) ×ˢ 𝓟 Width) (𝓝 x) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨R, _, hR⟩ := u.exists_end_mapsTo_of_isOpen out (K := Width) isCompact_Icc
      (U := ball x ε) isOpen_ball (by
        intro t _
        rw [ha out (chordParameter t)]
        exact mem_ball_self hε)
    apply eventually_prod_principal_iff.mpr
    cases out
    · exact (eventually_ge_atTop R).mono fun s hs t ht ↦ hR s t ht hs
    · exact (eventually_le_atBot (-R)).mono fun s hs t ht ↦ hR s t ht hs
  have hu : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap u.map) (Set.prod (univ : Set ℝ) Width) := by
    rw [← hclosed]
    exact u.smooth
  obtain ⟨C, hC, hRead⟩ := exists_cobordismFixedBoundary_centeredReadoutJets
    (ψ := ψ) ι contMDiff_trineSpatialInclusion hxψ hψ0 hu out hlim hγ.le
    (K := Width) (subset_refl _) k (fun j _ ↦ by
      simpa only [hclosed] using hjets j)
  obtain ⟨R, hR, htail⟩ := tail_eventually_exists out hRead
  refine ⟨C, R, hC, hR, fun s t ht hs ↦ ?_⟩
  have hfun : (fun z : Point ↦ ι (stripMap u.map z) -
      ι ((if out then output else input).val (chordParameter z.2))) =
      fun z : Point ↦ ι (stripMap u.map z) - ι x := by
    funext z
    rw [ha out (chordParameter z.2)]
  rw [hfun, hclosed]
  exact htail s (by cases out <;> exact hs) t ht

end JainFirst.Pairwise.TrineAmbient
