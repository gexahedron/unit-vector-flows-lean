module

public import JainFirst.Floer.RoundDiscProductSection
public import JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube

/-! Lift already-realized physical factor state variations to the actual
product tube through the verified raw completion splitting. -/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 115000

variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [MetricSpace N] [ChartedSpace K N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F}

local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation "R" => (fun z ↦ Submodule.prod (P z) (Q z))
local notation "G" => roundDiscProductDomainEquiv (p := p) P Q

/-- The state line in the original product completion maps to the literal
product of the two states' lines, with the exact joint inverse frame. -/
theorem roundDiscProductStateVariation
    (ma : W(P) → ℂ → M) (mb : W(Q) → ℂ → N) (x v : W(R)) (z : ℂ) (ξ : E × F)
    (a : TangentSpace I (ma (G x).1 z) ≃L[ℝ] E)
    (b : TangentSpace J (mb (G x).2 z) ≃L[ℝ] F)
    (ha : HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ ma ((G x).1 + s • (G v).1) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (a.symm ξ.1 : E)))
    (hb : HasMFDerivAt 𝓘(ℝ) J (fun s : ℝ ↦ mb ((G x).2 + s • (G v).2) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (b.symm ξ.2 : F))) :
    let L : ℝ →L[ℝ] (E × F) := (1 : ℝ →L[ℝ] ℝ).smulRight ((roundDiscProductTangentFrame a b).symm ξ : E × F)
    HasMFDerivAt 𝓘(ℝ) (I.prod J) (fun s : ℝ ↦ roundDiscProductMap ma mb (x + s • v) z) 0 L := by
  dsimp only
  have he : (fun s : ℝ ↦ roundDiscProductMap ma mb (x + s • v) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ (ma ((G x).1 + s • (G v).1) z, mb ((G x).2 + s • (G v).2) z)) := by
    apply Filter.Eventually.of_forall
    intro s
    change (ma (G (x + s • v)).1 z, mb (G (x + s • v)).2 z) = _
    rw [(G).map_add, (G).map_smul]
    rfl
  exact (roundDiscProductPhysicalVariation _ _ a b ξ ha hb).congr_of_eventuallyEq he

end JainFirst.NativeInterface.V2
