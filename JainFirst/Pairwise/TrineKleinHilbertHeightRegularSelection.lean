module

public import JainFirst.Pairwise.TrineKleinHilbertHeightJointCenter
public import JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm
public import JainFirst.Pairwise.TrineRelativeRegularSelection
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Fixed-weight regular selection in the actual first-height family

The common family Fredholm interval and the actual joint centres remove
the geometric input from residual selection. One positive weight is chosen
before the compatible parameter; one residual set then contains every
actual nonstationary strip on all sixteen chord strata.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local notation "Λ" => HilbertParameters

/-- A common interval is chosen before the compatible family and its
parameter. At each fixed weight in this interval, all actual
nonstationary strips are regular for a residual set of parameters. -/
theorem exists_trineKleinHilbertHeight_uniform_residual_regularStrips
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (F : TrineKleinHilbertHeightFamily ε)
      (δ : ℝ), 0 < δ → δ < γ →
      ∀ᶠ a in residual Λ,
        ∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
          (u : Strip (F.data a) input output),
          u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineHeight_uniform_residual_regularStrips ε hε hπ
  obtain ⟨ρ, hρ, hFredholm⟩ :=
    exists_prescribedHeight_family_uniform_fredholmCenter ε hε hπ
  refine ⟨min γ ρ, lt_min hγ hρ, fun F δ hδ hδγ ↦ ?_⟩
  apply hSelect F.data F.height F.roundEnds δ hδ
    (hδγ.trans_le (min_le_left _ _))
  intro a input output u hu
  obtain ⟨C⟩ := hFredholm (F.data a) (F.height a) (F.roundEnds a)
    δ hδ (hδγ.trans_le (min_le_right _ _)) input output u
  exact F.jointCenter hε hπ a u hu C

end JainFirst.Pairwise.TrineAmbient
