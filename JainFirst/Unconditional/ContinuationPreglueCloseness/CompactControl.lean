module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement
public import JainFirst.Unconditional.ContinuationChordMatching.Compact

/-! Original fixed-boundary compact families supply every endpoint
compactness and chord-confinement input.  The family and its selected
member remain literal throughout. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer NativeInterface.V2 StripCompactness Analysis
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000

variable {E : Type} [Fintype E]

local notation "X" => Dart E → UnitSphere
local notation "Ω" => sphereProductForm (Dart E)

/-- Both-sign confinement on one stored compact family member. -/
def CompactBreakingConfinement {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters)
    (L₀ L₁ : Set X) : Prop :=
  NativeBreakingConfinement (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁)
    (fun positive ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)

/-- Apply the original compact endpoint extraction, without creating an
ordered-levels witness or replacing either given component reading. -/
theorem compactBreakingConfinement {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters)
    {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg Pneg L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Ppos)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Ppos Ppos L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pneg L₀ L₁))
    (hFinP : Finite (HamiltonianChord Ppos L₀ L₁)) :
    CompactBreakingConfinement F b L₀ L₁ := by
  obtain ⟨Bl,hMl,hBl,hCl,hLagl,hrl⟩ := hL
  obtain ⟨Bu,hMu,hBu,hCu,hLagu,hru⟩ := hU
  have := hMl
  have := hMu
  have := hBl
  have := hBu
  have := hCl
  have := hCu
  have hc₀ : IsClosed L₀ := by
    rw [← hrl]
    exact (isCompact_range hLagl.isImmersion.contMDiff.continuous).isClosed
  have hc₁ : IsClosed L₁ := by
    rw [← hru]
    exact (isCompact_range hLagu.isImmersion.contMDiff.continuous).isClosed
  refine nativeBreakingConfinement_of_originalEnds
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (fun positive : Bool ↦ if positive then Ppos else Pneg)
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X))
    (fun positive ↦ ?_) (fun _ ↦ isCompact_univ)
    (fun input output positive ↦ ?_) (rN := 0) (rP := 1) ?_ ?_ (fun positive ↦ ?_)
  · cases positive
    · exact hLLN
    · exact hLLP
  · obtain ⟨δ,hδ,h⟩ := compact_selected_escaping_limits F b
      hLagl hLagu hc₀ hc₁ hrl hru positive
    refine ⟨δ,hδ,?_⟩
    intro w a ha A hA
    obtain ⟨σ,Z,v,hσ,-,-,hconc,hlim⟩ := h hδ le_rfl w a ha hA
    exact ⟨σ,Z,v,hσ,hconc,hlim⟩
  · simpa using compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b false
  · simpa using compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b true
  · cases positive
    · exact hFinN
    · exact hFinP

end JainFirst.Unconditional.ContinuationPreglueCloseness
