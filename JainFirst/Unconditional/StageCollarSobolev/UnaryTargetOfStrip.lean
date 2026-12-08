module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryEnds
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreSides
public import JainFirst.NativeInterface.V2.Sobolev

/-! Transport a genuine strip frame to the native polygon by the
actual inverse unary chart. This lemma makes no new selection
of coefficient tube, solution, trace planes or spectral gap. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ENNReal ContDiff Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip
open NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 4500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {d : PolygonDomain 1}

private theorem unaryInverse_contMDiffOn (d : PolygonDomain 1) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) ∞ (unaryStripCoordinate d) d.surface :=
  fun _z hz ↦ (unaryStripCoordinate_contDiffAt d hz).contMDiffAt.contMDiffWithinAt

/-- All mathematical fields in this lemma describe the literal corrected
strip, before transport. The target frame maps and their inverses are
not recomputed from a nearby reference section. -/
theorem unarySobolevRealization_of_original_strip_frame
    (D : Perturbation (form := form) d)
    (hD : ∀ i, (D.endChart i).toFun = (unaryEndChart d i).toFun)
    {δ gap : ℝ} (hGap : AdmissibleWeight δ gap) (br : Fin 2 → BraneData I M)
    (v : ℝ × ℝ → M)
    (F : ∀ q, TangentSpace I (v q) ≃L[ℝ] E)
    (planes : Fin 2 → ℂ → Submodule ℝ E)
    (hTrace : ∀ i z, z ∈ d.side i → ∀ w : TangentSpace I (v (unaryStripCoordinate d z)),
        F (unaryStripCoordinate d z) w ∈ planes i z ↔
          (br i).TangentAt (v (unaryStripCoordinate d z)) w)
    (hv : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ v closedStrip)
    (hNorm : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ closedStrip, ∀ w : TangentSpace I (v q),
        ‖F q w‖ ≤ C * ‖tangentSpaceCastModel I (v q) w‖ ∧
          ‖tangentSpaceCastModel I (v q) w‖ ≤ C * ‖F q w‖)
    (hLift : ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d.surface →
      ContMDiffOn 𝓘(ℝ,ℂ) (I.prod 𝓘(ℝ,E)) ∞
        (fun z ↦ Bundle.TotalSpace.mk' E (v (unaryStripCoordinate d z))
          ((F (unaryStripCoordinate d z)).symm (ξ z))) d.surface) :
    SobolevRealization D (originalUnarySobolevData d δ) δ gap 4 br
      (v ∘ unaryStripCoordinate d) (fun z ↦ F (unaryStripCoordinate d z)) planes := by
  refine ⟨⟨by norm_num, by simp⟩, hGap, originalUnarySobolevData_valid d δ,
    originalUnarySobolevData_cylindrical D hD δ, hTrace, ?_, ?_, hLift⟩
  · exact hv.comp (unaryInverse_contMDiffOn d) (fun _ hz ↦ unaryStripCoordinate_mem d hz)
  · obtain ⟨C,hC,h⟩ := hNorm
    exact ⟨C,hC,fun z hz ↦ h (unaryStripCoordinate d z) (unaryStripCoordinate_mem d hz)⟩

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unarySobolevRealization_of_original_strip_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unarySobolevRealization_of_original_strip_frame
