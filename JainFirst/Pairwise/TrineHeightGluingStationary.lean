module

public import JainFirst.Pairwise.TrineHeightStationaryWeight
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all JainFirst.Pairwise.TrineHeightStationaryPlanes
import all JainFirst.Native.StripAnalysis.StationaryDirectionalStrip

/-!
# Actual stationary comparison operators for trine gluing

The normalized simultaneous chart at the common chord determines the
literal stationary principal and both boundary planes. The prescribed
height gives one inverse interval before the datum, the chord or the
chart. It controls the full smooth weight transition and every constant
directional shift in the chosen closed weight interval.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) TrineProduct Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The original common chord supplies the central model with the entire
smooth weight transition at one interval chosen before all geometric data. -/
theorem exists_trineHeight_family_uniform_stationaryNeck_isInvertible
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (g : HamiltonianChord D globalTrine globalEquators)
      (ψ : Chart) (hx : g.val chordStart ∈ ψ.source),
      ψ (g.val chordStart) = 0 →
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) →
      ∀ (B : Bool → Submodule ℝ Fibre),
        ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false) →
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (B true) →
        ∀ δ : ℝ, |δ| < κ →
          (stripJetOperator 0 (fun side _ ↦ B side) 4
            (stripSmoothWeightSpliceSymbol (constantStripJetSymbol
              (triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph 0)) δ)).IsInvertible := by
  obtain ⟨κ,hκ,hInv⟩ := exists_trineHeight_uniform_smallWeight_principal_isInvertible ε hε hπ
  refine ⟨κ,hκ,fun D hH g ψ hx hz hFrame B hLower hUpper δ hδ ↦ ?_⟩
  have hI := hInv D hH g ψ hx hFrame hLower hUpper δ hδ
  have hB : (fun (side : Bool) (_ : ℝ) ↦ if side then B true else B false) =
      (fun (side : Bool) (_ : ℝ) ↦ B side) := by
    funext side s
    cases side <;> rfl
  rw [hB] at hI
  apply stationary_smoothWeightSplice_isInvertible B 4 _ δ
  rw [prescribedHeight_normalizedChart_structure_zero D g ψ hx hz hFrame]
  exact hI

/-- The same geometric end gap controls every constant directional model
in the closed selected interval. No strip-dependent perturbation radius
is used in the stationary comparison. -/
theorem exists_trineHeight_family_uniform_stationaryDirectional_isInvertible
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (g : HamiltonianChord D globalTrine globalEquators)
      (ψ : Chart) (hx : g.val chordStart ∈ ψ.source),
      ψ (g.val chordStart) = 0 →
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) →
      ∀ (B : Bool → Submodule ℝ Fibre),
        ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false) →
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (B true) →
        ∀ δ : ℝ, |δ| < κ → ∀ a : ℝ, |a| ≤ |δ| →
          (stripJetOperator 0 (fun side _ ↦ B side) 4
            (stripDirectionalSymbol (constantStripJetSymbol
              (triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph 0)) a)).IsInvertible := by
  obtain ⟨κ,hκ,hInv⟩ := exists_trineHeight_uniform_smallWeight_principal_isInvertible ε hε hπ
  refine ⟨κ,hκ,fun D hH g ψ hx hz hFrame B hLower hUpper δ hδ a ha ↦ ?_⟩
  have hB : (fun (side : Bool) (_ : ℝ) ↦ if side then B true else B false) =
      (fun (side : Bool) (_ : ℝ) ↦ B side) := by
    funext side s
    cases side <;> rfl
  have hGap (b : ℝ) (hb : |b| < κ) :
      (stripConstantPrincipal
        (triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph 0)
        b (fun side _ ↦ B side) 4).IsInvertible := by
    rw [prescribedHeight_normalizedChart_structure_zero D g ψ hx hz hFrame]
    have hI := hInv D hH g ψ hx hFrame hLower hUpper b hb
    rw [hB] at hI
    exact hI
  apply stationaryDirectionalStrip_isInvertible 4 B _ a (by norm_num)
  · exact hGap |a| (by simpa only [abs_abs] using ha.trans_lt hδ)
  · exact hGap (-|a|) (by simpa only [abs_neg,abs_abs] using ha.trans_lt hδ)

end JainFirst.Pairwise.TrineAmbient
