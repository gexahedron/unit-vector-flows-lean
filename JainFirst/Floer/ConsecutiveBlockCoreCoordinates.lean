module

public import JainFirst.Floer.ConsecutiveBlockInteriorHamiltonian
public import JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
public import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Floer.ConsecutiveBlockInteriorHamiltonian
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! The free source core is an actual open part of every stable marked polygon. -/

public noncomputable section

open Complex Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

local notation "h₁" => Nat.le_trans (by decide : 1 ≤ 2) hn
local notation "B" => ConsecutiveMarkBlock.entire h₁
local notation "W" => ConsecutiveMarkBlock.width (B) (finiteCoordinate d)

theorem entireBlock_width_pos : 0 < W := DomainTree.inputWidth_pos_of_stable d hn h₁

/-- The positive affine frame for the complete block, before returning to the disc. -/
def blockCoreAffineSource (ζ : ℂ) : ℂ := (finiteCoordinate d (B).first : ℂ) + (W : ℂ) * ζ

/-- The actual inverse of the complete block's coordinate, on the open upper half-plane. -/
def blockCoreParameterization (ζ : ℂ) : ℂ := fromOutputHalfPlane d (blockCoreAffineSource d hn ζ)

private theorem blockCoreAffineSource_im {ζ : ℂ} (hζ : 0 < ζ.im) :
    0 < (blockCoreAffineSource d hn ζ).im := by
  simp only [blockCoreAffineSource,add_im,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,zero_add]
  exact mul_pos (entireBlock_width_pos d hn) hζ

private theorem cayley_mem_openDisc_of_im_pos {w : ℂ} (hw : 0 < w.im) : cayley w ∈ openDisc := by
  have hNe : w + Complex.I ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    simp only [add_im,I_im,zero_im] at hIm
    linarith
  rw [openDisc,mem_ball_zero_iff,cayley,norm_div,div_lt_one (norm_pos_iff.mpr hNe)]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq]
  simp only [normSq_apply,sub_re,add_re,sub_im,add_im,I_re,I_im,sub_zero,add_zero]
  nlinarith

theorem blockCoreParameterization_mem_openDisc {ζ : ℂ} (hζ : 0 < ζ.im) :
    blockCoreParameterization d hn ζ ∈ openDisc :=
  (outputFrame d).interior_inv (cayley_mem_openDisc_of_im_pos (blockCoreAffineSource_im d hn hζ))

theorem blockCoreParameterization_mem_surface {ζ : ℂ} (hζ : 0 < ζ.im) :
    blockCoreParameterization d hn ζ ∈ d.surface :=
  DiscBoundaryExpansion.openDisc_subset_surface d (blockCoreParameterization_mem_openDisc d hn hζ)

theorem blockCoreParameterization_coordinate {ζ : ℂ} (hζ : 0 < ζ.im) :
    blockCoreDomainCoordinate d (B) (blockCoreParameterization d hn ζ) = ζ := by
  unfold blockCoreDomainCoordinate blockCoreParameterization blockCoreCoordinate
  rw [fromOutputHalfPlane_right d (blockCoreAffineSource_im d hn hζ).le,blockCoreAffineSource,
    add_comm,add_sub_cancel_right,mul_comm, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (entireBlock_width_pos d hn).ne')]

theorem blockCoreParameterization_contDiffAt {ζ : ℂ} (hζ : 0 < ζ.im) :
    ContDiffAt ℝ ∞ (blockCoreParameterization d hn) ζ :=
  contDiffAt_fromOutputHalfPlane (d := fun _ : ℂ ↦ d) contDiffAt_const
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) :
      ContDiffAt ℝ ∞ (blockCoreAffineSource d hn) ζ) (blockCoreAffineSource_im d hn hζ).le

theorem blockCoreDomainCoordinate_contDiffAt (C : ConsecutiveMarkBlock n) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (blockCoreDomainCoordinate d C) z := by
  let F (z : ℂ) := (finiteCoordinate d,outputHalfPlaneCoordinate d z)
  have hW : ContDiffAt ℝ ∞ (outputHalfPlaneCoordinate d) z :=
    contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ d) (z := id) contDiffAt_const contDiffAt_id hz
  exact (blockCoreCoordinate_contDiffAt C (p := F z) (coordinate_strictMono d)).comp z
    (contDiffAt_const.prodMk hW)

/-- The physical source differential is onto at every point of the upper core. -/
theorem blockCoreDomainCoordinate_fderiv_surjective {ζ : ℂ} (hζ : 0 < ζ.im) :
    Surjective (fderiv ℝ (blockCoreDomainCoordinate d (B)) (blockCoreParameterization d hn ζ)) := by
  let g := blockCoreParameterization d hn
  let f := blockCoreDomainCoordinate d (B)
  have hf := (blockCoreDomainCoordinate_contDiffAt d (B) (blockCoreParameterization_mem_surface d hn hζ)).differentiableAt (by simp)
  have hg := (blockCoreParameterization_contDiffAt d hn hζ).differentiableAt (by simp)
  have ho : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have hU : ∀ᶠ u : ℂ in 𝓝 ζ, 0 < u.im := ho.mem_nhds hζ
  have he : (id : ℂ → ℂ) =ᶠ[𝓝 ζ] f ∘ g :=
    hU.mono (fun _ hu ↦ (blockCoreParameterization_coordinate d hn hu).symm)
  have hD := ((hf.hasFDerivAt.comp ζ hg.hasFDerivAt).congr_of_eventuallyEq he).fderiv
  rw [fderiv_id] at hD
  intro v
  refine ⟨fderiv ℝ g ζ v,?_⟩
  exact (congrArg (fun A : ℂ →L[ℝ] ℂ ↦ A v) hD).symm

/-- The actual local coordinate differential is a real continuous linear equivalence. -/
def blockCoreDifferential {ζ : ℂ} (hζ : 0 < ζ.im) : ℂ ≃L[ℝ] ℂ := by
  let A := fderiv ℝ (blockCoreDomainCoordinate d (B)) (blockCoreParameterization d hn ζ)
  have hSurj : Surjective A := blockCoreDomainCoordinate_fderiv_surjective d hn hζ
  have hInj : Injective A := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr hSurj
  exact ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj)

theorem blockCoreDifferential_toContinuousLinearMap {ζ : ℂ} (hζ : 0 < ζ.im) :
    (blockCoreDifferential d hn hζ).toContinuousLinearMap =
      fderiv ℝ (blockCoreDomainCoordinate d (B)) (blockCoreParameterization d hn ζ) := by
  unfold blockCoreDifferential
  exact ContinuousLinearEquiv.coe_ofBijective _ _ _

theorem blockCoreParameterization_mem_entireBlockCore {ζ : ℂ} (hζ : 0 < ζ.im)
    (hNear : ‖ζ - Complex.I‖ < 1 / 4) :
    outputHalfPlaneCoordinate d (blockCoreParameterization d hn ζ) ∈ entireBlockCore h₁ (finiteCoordinate d) := by
  rw [blockCoreParameterization,fromOutputHalfPlane_right d (blockCoreAffineSource_im d hn hζ).le,
    entireBlockCore,mem_ball,dist_eq_norm,blockCoreAffineSource]
  have hEq : (finiteCoordinate d (B).first : ℂ) + (W : ℂ) * ζ -
      ((finiteCoordinate d (B).first : ℂ) + Complex.I * (W : ℂ)) = (W : ℂ)*(ζ-Complex.I) := by ring
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (entireBlock_width_pos d hn)]
  exact (mul_lt_mul_of_pos_left hNear (entireBlock_width_pos d hn)).trans_eq (by ring)

theorem exists_blockCorePoint : ∃ z ∈ openDisc,
    outputHalfPlaneCoordinate d z ∈ entireBlockCore h₁ (finiteCoordinate d) ∧
    blockCoreDomainCoordinate d (B) z = Complex.I := by
  have hI : 0 < Complex.I.im := by simp
  exact ⟨blockCoreParameterization d hn Complex.I,blockCoreParameterization_mem_openDisc d hn hI,
    blockCoreParameterization_mem_entireBlockCore d hn hI (by simp),blockCoreParameterization_coordinate d hn hI⟩

end JainFirst.NativeInterface.V2
