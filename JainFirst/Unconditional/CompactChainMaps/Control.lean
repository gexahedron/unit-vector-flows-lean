module
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactTailRealization
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TailSliceWidth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityNonnegative
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.HamiltonianImageStripData
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.StripCompactnessRescaling

/-! A uniform tangent norm bound follows from the actual ambient extension of the flow. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology NNReal

namespace JainFirst.Unconditional.CompactChainMaps

open Floer Floer.V4

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4096

variable {E : Type} [Fintype E]

local notation "Dt" => Dart E
local notation "X" => (Dt → UnitSphere)
local notation "Y" => (Dt → Vec3)
local notation "IX" => sphereProductModel Dt
local notation "Ω" => sphereProductForm Dt
local notation "hΩ" => sphereProductForm_isSymplectic Dt
local notation "ι" => sphereProductInclusion Dt
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => (Dt → EuclideanSpace ℝ (Fin 2))


theorem flow_derivative_control (P : StripData Ω) (a b : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ (z : X) (v : TangentSpace IX z),
      ‖tangentSpaceCastModel IX (chordFlow P (a t) (b t) z)
        (mfderiv IX IX (chordFlow P (a t) (b t)) z v)‖ ≤ B * ‖tangentSpaceCastModel IX z v‖ := by
  let U : Set (ℝ × Y) := univ ×ˢ (sphereProductAmbientOpen Dt : Set Y)
  let K : Set (ℝ × Y) := Icc (0 : ℝ) 1 ×ˢ range ι
  let F : ℝ × Y → Y := fun q ↦ ι (chordFlow P (a q.1) (b q.1) (sphereProductNormalize Dt q.2))
  have hU : IsOpen U := isOpen_univ.prod (sphereProductAmbientOpen Dt).isOpen
  have hK : IsCompact K := isCompact_Icc.prod
    (isCompact_range (sphereProductInclusion_contMDiff Dt).continuous)
  have hKU : K ⊆ U := by
    rintro ⟨t,y⟩ ⟨ht,x,rfl⟩
    exact ⟨mem_univ _,sphereProductInclusion_mem_ambientOpen Dt x⟩
  have hN : ContMDiffOn 𝓘(ℝ, ℝ × Y) IX ∞
      (sphereProductNormalize Dt ∘ Prod.snd) U :=
    (contMDiffOn_sphereProductNormalize Dt).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  have hS : ContMDiff 𝓘(ℝ, ℝ × Y) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun q : ℝ × Y ↦ (a q.1, b q.1)) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact ((ha.comp contDiff_fst).prodMk (hb.comp contDiff_fst)).contMDiff
  have hF : ContDiffOn ℝ 1 F U := contMDiffOn_iff_contDiffOn.1
    (((sphereProductInclusion_contMDiff Dt).comp_contMDiffOn
      ((chordFlow_contMDiff P (hΩ).isNondegenerate).comp_contMDiffOn
        (hS.contMDiffOn.prodMk hN))).of_le (by simp))
  have hder : ContinuousOn (fderiv ℝ F) K := by
    refine ((hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hKU).congr ?_
    intro z hz
    exact (fderivWithin_of_isOpen hU (hKU hz)).symm
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hder
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro t ht z v
  let ψ := chordFlow P (a t) (b t)
  have hz : (t,ι z) ∈ K := ⟨ht,mem_range_self _⟩
  have hd := ((hF _ (hKU hz)).contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt one_ne_zero
  let j : Y → ℝ × Y := fun x ↦ (t,x)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ Y) (ι z) :=
    (hasFDerivAt_const t (ι z) (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
  have hg := hd.hasFDerivAt.comp (ι z) hj
  have hψ : MDifferentiableAt IX IX ψ z :=
    CylindricalEndData.ImageEnd.Transport.mdifferentiableAt_chordFlow P (hΩ).isNondegenerate (a t) (b t) z
  have hι := (sphereProductInclusion_contMDiff Dt).mdifferentiable (by simp)
  have he : ι ∘ ψ = (F ∘ j) ∘ ι := by
    funext x
    simp only [Function.comp_apply,F,j,ψ,sphereProductNormalize_inclusion]
  have h := DFunLike.congr_fun (mfderiv_comp z (hι (ψ z)) hψ) v
  rw [he,mfderiv_comp z hg.differentiableAt.mdifferentiableAt (hι z),mfderiv_eq_fderiv,
      hg.fderiv] at h
  rw [← norm_mvfderiv_sphereProductInclusion Dt (ψ z),← norm_mvfderiv_sphereProductInclusion Dt z]
  let a₀ := mvfderiv IX ι z v
  have he' : fderiv ℝ F (t,ι z) (0,a₀) =
      mvfderiv IX ι (ψ z) (mfderiv IX IX ψ z v) := h
  rw [← he']
  have hb' := (fderiv ℝ F (t,ι z)).le_of_opNorm_le (le_trans (hB _ hz) (le_max_right 1 _)) (0,a₀)
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hb'

end JainFirst.Unconditional.CompactChainMaps
