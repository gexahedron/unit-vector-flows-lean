module

public import JainFirst.Floer.ConsecutiveBlockBodyStructures
public import JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates

/-! On each literal fixed polygon the compatible variation is supported in a
compact subset of its open interior. -/

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (d : PolygonDomain n)

private def blockBodyImage (B : ConsecutiveMarkBlock n) (ζ : ℂ) : ℂ :=
  fromOutputHalfPlane d ((finiteCoordinate d B.first : ℂ) + (B.width (finiteCoordinate d) : ℂ) * ζ)

private theorem blockBodyImage_affine_im_pos {B : ConsecutiveMarkBlock n}
    (hB : 0 < B.width (finiteCoordinate d)) {ζ : ℂ} (hζ : ζ ∈ closedBall Complex.I (1 / 4)) :
    0 < ((finiteCoordinate d B.first : ℂ) + (B.width (finiteCoordinate d) : ℂ) * ζ).im := by
  have hζ' : ‖ζ - Complex.I‖ ≤ 1/4 := by simpa only [mem_closedBall,dist_eq_norm] using hζ
  have hIm := (abs_im_le_norm (ζ - Complex.I)).trans hζ'
  rw [sub_im,I_im] at hIm
  have hζPos : 0 < ζ.im := by linarith [(abs_le.mp hIm).1]
  simp only [add_im,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,zero_add]
  exact mul_pos hB hζPos

/-- A common finite compact support for all the body profiles of this domain. -/
def blockBodyCompactSupport : Set ℂ :=
  ⋃ B : ConsecutiveMarkBlock n, if 0 < B.width (finiteCoordinate d)
    then blockBodyImage d B '' closedBall Complex.I (1 / 4) else ∅

theorem isCompact_blockBodyCompactSupport : IsCompact (blockBodyCompactSupport d) := by
  unfold blockBodyCompactSupport
  apply isCompact_iUnion
  intro B
  split
  next hB =>
    apply (isCompact_closedBall Complex.I (1 / 4)).image_of_continuousOn
    intro ζ hζ
    have hA : ContDiffAt ℝ ∞ (fun u : ℂ ↦
        (finiteCoordinate d B.first : ℂ) + (B.width (finiteCoordinate d) : ℂ) * u) ζ :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    exact ((contDiffAt_fromOutputHalfPlane (d := fun _ : ℂ ↦ d) contDiffAt_const hA
      (blockBodyImage_affine_im_pos d hB hζ).le).continuousAt.continuousWithinAt)
  next => exact isCompact_empty

theorem blockBodyCompactSupport_subset_openDisc : blockBodyCompactSupport d ⊆ openDisc := by
  intro z hz
  obtain ⟨B,h⟩ := mem_iUnion.1 hz
  by_cases hB : 0 < B.width (finiteCoordinate d)
  · rw [ite_eq_left hB] at h
    obtain ⟨ζ,hζ,rfl⟩ := h
    exact (outputFrame d).interior_inv
      (cayley_mem_openDisc_of_im_pos (blockBodyImage_affine_im_pos d hB hζ))
  · rw [ite_eq_right hB] at h
    exact h.elim

theorem mem_blockBodyCompactSupport_of_active {z : ℂ} (hz : z ∈ d.surface)
    (B : ConsecutiveMarkBlock n)
    (hB : blockBodyWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ≠ 0) :
    z ∈ blockBodyCompactSupport d := by
  let x := finiteCoordinate d
  let w := outputHalfPlaneCoordinate d z
  let ζ := blockCoreCoordinate x B w
  have hWidth := (blockBodyWeight_support (coordinate_strictMono d) hB).1
  have hQuad : blockCoreBump ζ ≠ 0 := fun h ↦ hB (by rw [blockBodyWeight,h,mul_zero])
  have hNear := blockCoreBump_support hQuad
  have hEq : (x B.first : ℂ) + (B.width x : ℂ) * ζ = w := by
    unfold ζ blockCoreCoordinate
    rw [mul_comm (B.width x : ℂ),div_mul_cancel₀ _ (ofReal_ne_zero.mpr hWidth.ne')]
    ring
  apply mem_iUnion.2
  refine ⟨B,?_⟩
  rw [ite_eq_left hWidth]
  refine ⟨ζ,by rw [mem_closedBall,dist_eq_norm]; exact hNear.le,?_⟩
  change fromOutputHalfPlane d ((x B.first : ℂ) + (B.width x : ℂ) * ζ) = z
  rw [hEq,fromOutputHalfPlane_left d hz]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- Off the compact interior support the compatible variation is exactly the original
angular structure. -/
theorem blockBodyStructure_eq_base_off_compact
    (P : O → O → StripData form) (X : Fin (n+1) → O)
    (h₀ : form.Compatible J₀) (J : ℂ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ ζ, form.Compatible (J ζ)) {z : ℂ} (hz : z ∈ d.surface)
    (hOut : z ∉ blockBodyCompactSupport d) :
    blockBodyStructure P X h₀ J hJ d z = blockStructure P X h₀ d z :=
  blockBodyStructure_eq_base P X h₀ J hJ d hz
    (fun B hB ↦ (hOut (mem_blockBodyCompactSupport_of_active d hz B hB)).elim)

end JainFirst.NativeInterface.V2

