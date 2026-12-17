module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.NativeInterface.Ends
import all JainFirst.NativeInterface.Ends
import all JainFirst.Native.BlockF2TraceBound
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The trine section's actual centered first-jet tail data

At a constant chord, the native all-orders estimates applied to the
extended chart give the first-jet profile of its centered partial
diffeomorphism. The derivatives remain the within derivatives on the
full closed cylindrical strip.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2700000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)

/-- Translation by the actual chart value of the chord. -/
private def trineSpatialChartCentering (a : TrineProduct) :
    Diffeomorph 𝓘(ℝ, Fibre) 𝓘(ℝ, Fibre) Fibre Fibre ∞ where
  toEquiv := Equiv.subRight (extChartAt I₃ a a)
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The actual native extended chart translated to send the end to zero. -/
private def trineSpatialCenteredEndChart (a : TrineProduct) :
    PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞ :=
  (extChartPartialDiffeomorph I₃ ∞ a).trans (trineSpatialChartCentering a).toPartialDiffeomorph

private theorem trineSpatialCenteredEndChart_source (a : TrineProduct) :
    (trineSpatialCenteredEndChart a).source = (extChartAt I₃ a).source := by
  rw [trineSpatialCenteredEndChart, PartialDiffeomorph.trans_source]
  change (extChartPartialDiffeomorph I₃ ∞ a).source ∩
    (extChartPartialDiffeomorph I₃ ∞ a) ⁻¹' (univ : Set Fibre) = _
  rw [preimage_univ, inter_univ, extChartPartialDiffeomorph_source,
    (isOpen_extChartAt_target a).interior_eq]
  exact inter_eq_left.mpr (extChartAt I₃ a).mapsTo

private theorem trineSpatialCenteredEndChart_apply (a x : TrineProduct) :
    trineSpatialCenteredEndChart a x = extChartAt I₃ a x - extChartAt I₃ a a := by
  rw [trineSpatialCenteredEndChart, PartialDiffeomorph.coe_trans, Function.comp_apply]
  change (extChartPartialDiffeomorph I₃ ∞ a) x - extChartAt I₃ a a = _
  rw [coe_extChartPartialDiffeomorph]

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)

/-- Constant actual chords and the proved native decay give centered geometric
first-jet estimates uniformly up to both boundary edges. -/
theorem exists_trineSpatialCenteredEndProfile {γ : ℝ} (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a) :
    ∃ (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞),
      a ∈ ψ.source ∧ ψ a = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
        stripMap u.map (s, t) ∈ ψ.source ∧
        ‖ψ (stripMap u.map (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u.map) S (s, t)‖ ≤
          C * Real.exp (-γ * |s|) := by
  let ψ := trineSpatialCenteredEndChart a
  have haS : a ∈ (extChartAt I₃ a).source := mem_extChartAt_source _
  have hx : ∀ t ∈ Width, (if out then output else input).val (chordParameter t) ∈
      (extChartAt I₃ a).source := by
    intro t _
    rw [ha (chordParameter t)]
    exact haS
  have hK := hDecay out a Width isCompact_Icc (subset_refl _) hx
  let ξ := ψ ∘ stripMap u.map
  have hξ : (fun z : Point ↦ extChartAt I₃ a (stripMap u.map z) -
      extChartAt I₃ a ((if out then output else input).val (chordParameter z.2))) = ξ := by
    funext w
    rw [ha (chordParameter w.2)]
    exact (trineSpatialCenteredEndChart_apply a _).symm
  have hk (k : ℕ) : ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      stripMap u.map (s, t) ∈ ψ.source ∧ ‖iteratedFDerivWithin ℝ k ξ S (s, t)‖ ≤
        C * Real.exp (-γ * |s|) := by
    obtain ⟨C, R, hC, _, hR⟩ := hK k
    rw [hξ] at hR
    have hcut : ∀ᶠ s in tail out, if out then s ≤ -R else R ≤ s := by
      cases out
      · exact eventually_ge_atTop R
      · exact eventually_le_atBot (-R)
    refine ⟨C, hC, hcut.mono fun s hs t ht ↦ ?_⟩
    simpa only [ψ, trineSpatialCenteredEndChart_source] using hR s t ht hs
  obtain ⟨C₀, hC₀, h₀⟩ := hk 0
  obtain ⟨C₁, hC₁, h₁⟩ := hk 1
  refine ⟨ψ, ?_, ?_, C₀ + C₁ + 1, by positivity, ?_⟩
  · simpa only [ψ, trineSpatialCenteredEndChart_source] using haS
  · exact (trineSpatialCenteredEndChart_apply a a).trans (sub_self _)
  filter_upwards [h₀, h₁] with s hzero hone
  intro t ht
  have hZ := (hzero t ht).2
  have hO := (hone t ht).2
  rw [norm_iteratedFDerivWithin_zero] at hZ
  rw [norm_iteratedFDerivWithin_one ξ (uniqueDiffOn_closedStrip (s, t) ht)] at hO
  refine ⟨(hzero t ht).1, ?_⟩
  change ‖ξ (s, t)‖ + ‖fderivWithin ℝ ξ S (s, t)‖ ≤ _
  exact (add_le_add hZ hO).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

end JainFirst.Pairwise.TrineAmbient
