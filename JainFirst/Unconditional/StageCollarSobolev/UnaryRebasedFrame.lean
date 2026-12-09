module

public import JainFirst.NativeInterface.V2.Sobolev
public import JainFirst.Floer.V4.Cards.NodesDomains

/-! Transporting a target frame to the native configuration is only a
dependent type cast when the two actual source maps agree pointwise. -/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ENNReal ContDiff Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

def originalUnaryRebasedFrame (q u : ℂ → M) (B : BundleFrame (I := I) q) :
    BundleFrame (I := I) u :=
  fun z ↦ (tangentSpaceCast I _ _).trans (B z)

theorem originalUnaryRebasedFrame_sobolev {d : Domain 1}
    {Q : Perturbation (form := form) d} {source : SobolevData}
    {δ gap : ℝ} {br : Fin 2 → BraneData I M} {q u : ℂ → M}
    {B : BundleFrame (I := I) q} {P : Fin 2 → ℂ → Submodule ℝ E}
    (hEq : EqOn u q d.surface)
    (h : SobolevRealization Q source δ gap 4 br q B P) :
    SobolevRealization Q source δ gap 4 br u (originalUnaryRebasedFrame q u B) P := by
  obtain ⟨hp,hGap,hValid,hCyl,hBound,hSmooth,hNorm,hSect⟩ := h
  refine ⟨hp,hGap,hValid,hCyl,?_,hSmooth.congr hEq,?_,?_⟩
  · intro i z hz v
    let w : E := v
    let S (y : M) := B z w ∈ P i z ↔ (br i).TangentAt y
      (show TangentSpace I y from w)
    change S (u z)
    rw [hEq (d.side_subset_surface i hz)]
    exact hBound i z hz w
  · obtain ⟨K,hK,hK₀⟩ := hNorm
    exact ⟨K,hK,fun z hz v ↦ hK₀ z hz (show E from v)⟩
  · intro ξ hξ
    apply (hSect ξ hξ).congr
    intro z hz
    apply Bundle.TotalSpace.ext
    · exact hEq hz
    · apply heq_of_eq
      rfl

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.originalUnaryRebasedFrame_sobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.originalUnaryRebasedFrame_sobolev
