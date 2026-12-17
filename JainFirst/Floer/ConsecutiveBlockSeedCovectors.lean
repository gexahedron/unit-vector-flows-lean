module

public import JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
public import JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreCalculus
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! The isolated seed realizes an entire compactly supported source covector, not just
its value at one point. The physical perturbation remains zero on the rest of its polygon. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

local notation "h₁" => Nat.le_trans (show (1 : ℕ) ≤ 2 from by decide) hn
local notation "B" => ConsecutiveMarkBlock.entire h₁
local notation "fromCore" => blockCoreParameterization d hn
local notation "toCore" => blockCoreDomainCoordinate d (B)

private theorem im_pos_of_norm_sub_I_le {ζ : ℂ} (h : ‖ζ - Complex.I‖ ≤ 1/8) : 0 < ζ.im := by
  have h' := (abs_im_le_norm (ζ - Complex.I)).trans h
  rw [sub_im,I_im] at h'
  linarith [(abs_le.mp h').1]

/-- A nonempty open region with disjoint prescribed collars and exact isolated body access. -/
def blockSeedFreeRegion : Set ℂ := fromCore '' ball Complex.I (1 / 16)

theorem blockSeedFreeRegion_subset_openDisc : blockSeedFreeRegion d hn ⊆ openDisc := by
  rintro _ ⟨ζ,hζ,rfl⟩
  have hZ : ‖ζ - Complex.I‖ < 1/16 := by simpa only [mem_ball,dist_eq_norm] using hζ
  exact blockCoreParameterization_mem_openDisc d hn (im_pos_of_norm_sub_I_le (by linarith))

theorem blockSeedFreeRegion_nonempty : (blockSeedFreeRegion d hn).Nonempty :=
  ⟨fromCore Complex.I,Complex.I,mem_ball_self (by norm_num),rfl⟩

theorem isOpen_blockSeedFreeRegion : IsOpen (blockSeedFreeRegion d hn) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hzOpen := blockSeedFreeRegion_subset_openDisc d hn hz
  have hzSurface := DiscBoundaryExpansion.openDisc_subset_surface d hzOpen
  have hzF : toCore z ∈ ball Complex.I (1/16) := by
    obtain ⟨ζ,hζ,rfl⟩ := hz
    have hζ' : ‖ζ - Complex.I‖ < 1/16 := by simpa only [mem_ball,dist_eq_norm] using hζ
    rwa [blockCoreParameterization_coordinate d hn (im_pos_of_norm_sub_I_le (by linarith))]
  have hf := (blockCoreDomainCoordinate_contDiffAt d (B) hzSurface).continuousAt
  filter_upwards [isOpen_ball.mem_nhds hzOpen,hf.preimage_mem_nhds (isOpen_ball.mem_nhds hzF)] with w hw hF
  exact ⟨toCore w,hF,blockCoreParameterization_sourcePoint d hn
    (DiscBoundaryExpansion.openDisc_subset_surface d hw)⟩

private theorem coreInverse_fderiv_comp {z : ℂ} (hz : z ∈ openDisc)
    (hzF : 0 < (toCore z).im) :
    (fderiv ℝ fromCore (toCore z)).comp (fderiv ℝ toCore z) = ContinuousLinearMap.id ℝ ℂ := by
  have hS : d.surface ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hInv : fromCore ∘ toCore =ᶠ[𝓝 z] id := by
    filter_upwards [hS] with w hw
    exact blockCoreParameterization_sourcePoint d hn hw
  have hf := (blockCoreDomainCoordinate_contDiffAt d (B)
    (DiscBoundaryExpansion.openDisc_subset_surface d hz)).differentiableAt (by simp)
  have hg := (blockCoreParameterization_contDiffAt d hn hzF).differentiableAt (by simp)
  rw [← fderiv_comp z hg hf,hInv.fderiv_eq,fderiv_id]

private def seedInverseCutoff (ζ : ℂ) : ℝ :=
  cutOff ((1 / 16 : ℝ)^2) ((1 / 8 : ℝ)^2) (normSq (ζ - Complex.I))

private theorem seedInverseCutoff_contDiff : ContDiff ℝ ∞ seedInverseCutoff :=
  (cutOff_contDiff _ _).comp (ProjectiveBlock.contDiff_normSq.comp (contDiff_id.sub contDiff_const))

private theorem seedInverseCutoff_eq_zero {ζ : ℂ} (h : 1/8 ≤ ‖ζ - Complex.I‖) :
    seedInverseCutoff ζ = 0 := by
  apply cutOff_zero (by norm_num)
  rw [normSq_eq_norm_sq]
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 h

private theorem seedInverseCutoff_eq_one {ζ : ℂ} (h : ‖ζ - Complex.I‖ ≤ 1/16) :
    seedInverseCutoff ζ = 1 := by
  apply cutOff_one (by norm_num)
  rw [normSq_eq_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

set_option maxHeartbeats 2000000 in
/-- Pull a whole prescribed covector supported in the free region into the isolated
seed profile. Equality holds on the entire original punctured surface. -/
theorem exists_blockSeedHamiltonian_eq_covector
    (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (hK : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2 v))
    (hSupport : ∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) :
    ∃ η : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v)) ∧
      ∀ z ∈ d.surface, ∀ x, blockSeedHamiltonian n η d z x = K z x := by
  let a := blockSeedSelector n (finiteCoordinate d) (B)
  have ha : a ≠ 0 := (blockSeedSelector_entire_positive h₁ _ (coordinate_strictMono d)).ne'
  let η (ζ : ℂ) (x : M) := (a⁻¹ * seedInverseCutoff ζ) • (K (fromCore ζ) x).comp (fderiv ℝ fromCore ζ)
  refine ⟨η,?_,?_⟩
  · intro v p
    by_cases hp : ‖p.1 - Complex.I‖ ≤ 1/8
    · let G (q : ℝ × ℂ) := fromCore q.2
      have hBase : ContDiffAt ℝ ∞ (blockCoreParameterization d hn) p.1 :=
        blockCoreParameterization_contDiffAt d hn (im_pos_of_norm_sub_I_le hp)
      have hG : ContDiffAt ℝ ∞ G (0,p.1) := ContDiffAt.comp (0,p.1) (g := blockCoreParameterization d hn) hBase
        (f := (Prod.snd : ℝ × ℂ → ℂ)) contDiffAt_snd
      let j (q : ℂ × M) := (((0 : ℝ),q.1),q.2)
      have hj : ContMDiff (𝓘(ℝ,ℂ).prod I) (𝓘(ℝ,ℝ × ℂ).prod I) ∞ j :=
        (contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd
      have hPull := (coreSourceCovector_contMDiffAt K hK hG p.2 v).comp p hj.contMDiffAt
      have hβ : ContMDiffAt (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞
          (fun q : ℂ × M ↦ a⁻¹ * seedInverseCutoff q.1) p :=
        contMDiffAt_const.mul ((seedInverseCutoff_contDiff.contMDiff).contMDiffAt.comp p contMDiffAt_fst)
      exact hβ.mul hPull
    · have hN : ∀ᶠ q : ℂ × M in 𝓝 p, 1/8 ≤ ‖q.1 - Complex.I‖ :=
        (((continuous_fst.sub continuous_const).norm).continuousAt.eventually
          (lt_mem_nhds (lt_of_not_ge hp))).mono fun _ h ↦ h.le
      have hZero : ContMDiffAt (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun _ : ℂ × M ↦ (0 : ℝ)) p :=
        contMDiffAt_const
      apply hZero.congr_of_eventuallyEq
      filter_upwards [hN] with q hq
      simp only [η,seedInverseCutoff_eq_zero hq,mul_zero,zero_smul,zero_apply]
  · intro z hz x
    have hInv := blockCoreParameterization_sourcePoint d hn hz
    rw [blockSeedHamiltonian_at_seed_arity η d h₁]
    change (blockFreeWeight (finiteCoordinate d) (outputHalfPlaneCoordinate d z) * a * blockCoreBump (toCore z)) •
      (η (toCore z) x).comp (fderiv ℝ toCore z) = K z x
    by_cases hFree : z ∈ blockSeedFreeRegion d hn
    · obtain ⟨ζ,hζ,hzEq⟩ := hFree
      have hζNear : ‖ζ - Complex.I‖ < 1/16 := by simpa only [mem_ball,dist_eq_norm] using hζ
      have hζPos := im_pos_of_norm_sub_I_le (show ‖ζ - Complex.I‖ ≤ 1/8 by linarith)
      have hF : toCore z = ζ := by rw [← hzEq,blockCoreParameterization_coordinate d hn hζPos]
      have hzOpen := blockSeedFreeRegion_subset_openDisc d hn ⟨ζ,hζ,hzEq⟩
      have hCore : outputHalfPlaneCoordinate d z ∈ entireBlockCore h₁ (finiteCoordinate d) := by
        rw [← hzEq]
        exact blockCoreParameterization_mem_entireBlockCore d hn hζPos (by linarith)
      have hWeight := blockFreeWeight_one_on_entireBlockCore h₁ _ (coordinate_strictMono d)
        (entireBlock_width_pos d hn) hCore
      have hNear : ‖toCore z - Complex.I‖ ≤ 1/16 := hF.symm ▸ hζNear.le
      have hB := blockCoreBump_one (show ‖toCore z - Complex.I‖ ≤ 1/8 by linarith)
      have hDerivative := coreInverse_fderiv_comp d hn hzOpen (hF.symm ▸ hζPos)
      have hv (v : ℂ) : fderiv ℝ fromCore (toCore z) (fderiv ℝ toCore z v) = v := DFunLike.congr_fun hDerivative v
      rw [hWeight,hB,one_mul,mul_one]
      ext v
      change a * ((a⁻¹ * seedInverseCutoff (toCore z)) * K (fromCore (toCore z)) x (fderiv ℝ fromCore (toCore z) (fderiv ℝ toCore z v))) = K z x v
      rw [hInv,hv,seedInverseCutoff_eq_one hNear,mul_one,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
    · simp only [η,hInv,hSupport z hFree x,ContinuousLinearMap.zero_comp,smul_zero]

end JainFirst.NativeInterface.V2

