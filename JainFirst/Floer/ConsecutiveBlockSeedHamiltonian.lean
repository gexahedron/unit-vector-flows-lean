module

public import JainFirst.Floer.ConsecutiveBlockSeedSelector
public import JainFirst.Floer.ConsecutiveBlockCoreAction
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates

/-! A fixed-arity seed has genuine local source support at its own arity. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {M : Type} {n : ℕ}

/-- Propagate a seed inside a block according to its number of separated input marks. -/
def blockSeedHamiltonian (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ) (d : PolygonDomain n)
    (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let y := finiteCoordinate d
  let w := outputHalfPlaneCoordinate d z
  blockFreeWeight y w • ∑ B : ConsecutiveMarkBlock n,
    (blockSeedSelector r y B * blockExteriorWeight y B w * blockCoreBump (blockCoreDomainCoordinate d B z)) •
      (η (blockCoreDomainCoordinate d B z) x).comp (fderiv ℝ (blockCoreDomainCoordinate d B) z)

theorem blockSeedHamiltonian_zero_of_unit_mask (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (z : ℂ) (x : M) (B : ConsecutiveMarkBlock n)
    (hB : blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1) :
    blockSeedHamiltonian r η d z x = 0 := by
  simp only [blockSeedHamiltonian,blockFreeWeight_eq_zero B hB,zero_smul]

/-- At the seed arity no proper block contributes anywhere on the domain. -/
theorem blockSeedHamiltonian_at_seed_arity (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (hn : 1 ≤ n) (z : ℂ) (x : M) :
    let B := ConsecutiveMarkBlock.entire hn
    let y := finiteCoordinate d
    let w := outputHalfPlaneCoordinate d z
    let ζ := blockCoreDomainCoordinate d B z
    blockSeedHamiltonian n η d z x =
      (blockFreeWeight y w * blockSeedSelector n y B * blockCoreBump ζ) •
        (η ζ x).comp (fderiv ℝ (blockCoreDomainCoordinate d B) z) := by
  intro B y w ζ
  dsimp only [blockSeedHamiltonian]
  rw [Finset.sum_eq_single B]
  · rw [blockExteriorWeight_entire hn, mul_one,smul_smul,mul_assoc]
  · intro C _ hC
    rw [blockSeedSelector_proper_at_seed_arity hn _ C hC,zero_mul,zero_mul,zero_smul]
  · simp

local notation "stable" => (Nat.le_trans (by decide : 1 ≤ 2))

/-- The core inverse returns the same physical source point throughout its original surface. -/
theorem blockCoreParameterization_sourcePoint (d : PolygonDomain n) (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ d.surface) :
    blockCoreParameterization d hn (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire (stable hn)) z) = z := by
  let B := ConsecutiveMarkBlock.entire (stable hn)
  let W := B.width (finiteCoordinate d)
  have hW : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr (entireBlock_width_pos d hn).ne'
  have h : blockCoreAffineSource d hn (blockCoreDomainCoordinate d B z) = outputHalfPlaneCoordinate d z := by
    unfold blockCoreAffineSource blockCoreDomainCoordinate blockCoreCoordinate
    change (finiteCoordinate d B.first : ℂ) +
      (W : ℂ) * ((outputHalfPlaneCoordinate d z - (finiteCoordinate d B.first : ℂ)) / (W : ℂ)) = _
    rw [mul_comm (W : ℂ),div_mul_cancel₀ _ hW]
    ring
  rw [blockCoreParameterization,h,fromOutputHalfPlane_left d hz]

/-- Localization of the seed in its physical source coordinate, with no repeated proper-block terms. -/
theorem blockSeedHamiltonian_zero_outside_source (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (hn : 2 ≤ n) (U : Set ℂ)
    (hη : ∀ u ∉ U, ∀ x, η u x = 0) {z : ℂ} (hz : z ∈ d.surface)
    (hOutside : z ∉ blockCoreParameterization d hn '' U) (x : M) :
    blockSeedHamiltonian n η d z x = 0 := by
  let B := ConsecutiveMarkBlock.entire (stable hn)
  have hξ : blockCoreDomainCoordinate d B z ∉ U := fun h ↦
    hOutside ⟨_,h,blockCoreParameterization_sourcePoint d hn hz⟩
  rw [blockSeedHamiltonian_at_seed_arity η d (stable hn),hη _ hξ x,ContinuousLinearMap.zero_comp,smul_zero]

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

/-- Supplied smooth source cutoffs yield exact isolated covectors at any chosen inner-core point. -/
theorem exists_blockSeedHamiltonian_isolated (d : PolygonDomain n) (hn : 2 ≤ n)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hInner : ‖ζ - Complex.I‖ ≤ 1 / 8)
    (U : Set ℂ) (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβζ : β ζ = 1)
    (hβU : ∀ u ∉ U, β u = 0)
    (K : M → ℂ →L[ℝ] ℝ) (hK : ∀ v, ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ K x v)) :
    ∃ η : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun s : ℂ × M ↦ η s.1 s.2 v)) ∧
      (∀ z ∈ d.surface, z ∉ blockCoreParameterization d hn '' U → ∀ x, blockSeedHamiltonian n η d z x = 0) ∧
      ∀ x, blockSeedHamiltonian n η d (blockCoreParameterization d hn ζ) x = K x := by
  let h₁ := stable hn
  let B := ConsecutiveMarkBlock.entire h₁
  let s := blockSeedSelector n (finiteCoordinate d) B
  let L := blockCoreDifferential d hn hζ
  let η (u : ℂ) (x : M) := (s⁻¹ * β u) • (K x).comp L.symm.toContinuousLinearMap
  have hs : s ≠ 0 := (blockSeedSelector_entire_positive h₁ _ (coordinate_strictMono d)).ne'
  have hηU (u : ℂ) (hu : u ∉ U) (x : M) : η u x = 0 := by simp only [η,hβU u hu,mul_zero,zero_smul]
  refine ⟨η,?_,fun z hz h x ↦ blockSeedHamiltonian_zero_outside_source η d hn U hηU hz h x,fun x ↦ ?_⟩
  · intro v
    have hβ' : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ β p.1) :=
      hβ.contMDiff.comp contMDiff_fst
    exact (contMDiff_const.mul hβ').mul ((hK (L.symm v)).comp contMDiff_snd)
  have hW := entireBlock_width_pos d hn
  have hCore := blockCoreParameterization_mem_entireBlockCore d hn hζ (hInner.trans_lt (by norm_num))
  have hF := blockFreeWeight_one_on_entireBlockCore h₁ _ (coordinate_strictMono d) hW hCore
  have hCoord := blockCoreParameterization_coordinate d hn hζ
  rw [blockSeedHamiltonian_at_seed_arity η d h₁,hF,hCoord,blockCoreBump_one hInner,one_mul,mul_one,
    ← blockCoreDifferential_toContinuousLinearMap d hn hζ]
  ext v
  change s * ((s⁻¹ * β ζ) * K x (L.symm (L v))) = K x v
  rw [hβζ,mul_one,L.symm_apply_apply,← mul_assoc,mul_inv_cancel₀ hs,one_mul]

/-- A genuine smooth seed is supported inside any prescribed neighborhood of the physical core point. -/
theorem exists_blockSeedHamiltonian_isolated_in_open (d : PolygonDomain n) (hn : 2 ≤ n)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hInner : ‖ζ - Complex.I‖ ≤ 1 / 8)
    (S : Set ℂ) (hS : IsOpen S) (hzS : blockCoreParameterization d hn ζ ∈ S)
    (K : M → ℂ →L[ℝ] ℝ) (hK : ∀ v, ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ K x v)) :
    ∃ η : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun s : ℂ × M ↦ η s.1 s.2 v)) ∧
      (∀ z ∈ d.surface, z ∉ S → ∀ x, blockSeedHamiltonian n η d z x = 0) ∧
      ∀ x, blockSeedHamiltonian n η d (blockCoreParameterization d hn ζ) x = K x := by
  let U := blockCoreParameterization d hn ⁻¹' S
  have hU : U ∈ 𝓝 ζ := (blockCoreParameterization_contDiffAt d hn hζ).continuousAt.preimage_mem_nhds
    (hS.mem_nhds hzS)
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp hU
  let β (u : ℂ) := cutOff 0 (ε^2) (normSq (u-ζ))
  have hβ : ContDiff ℝ ∞ β := (cutOff_contDiff _ _).comp
    (ProjectiveBlock.contDiff_normSq.comp (contDiff_id.sub contDiff_const))
  have hε₂ : 0 < ε^2 := sq_pos_of_pos hε
  have hβζ : β ζ = 1 := by
    unfold β
    apply cutOff_one hε₂
    simp only [sub_self,normSq_zero,le_refl]
  have hβU (u : ℂ) (hu : u ∉ U) : β u = 0 := by
    apply cutOff_zero hε₂
    have hdist : ε ≤ ‖u-ζ‖ := le_of_not_gt (fun h ↦ hu (hSub (by rwa [mem_ball,dist_eq_norm])))
    rw [normSq_eq_norm_sq]
    exact (sq_le_sq₀ hε.le (norm_nonneg _)).mpr hdist
  obtain ⟨η,hη,hSupport,hRead⟩ := exists_blockSeedHamiltonian_isolated d hn hζ hInner U β hβ hβζ hβU K hK
  refine ⟨η,hη,fun z hz hN ↦ hSupport z hz ?_,hRead⟩
  rintro ⟨u,hu,rfl⟩
  exact hN hu

end JainFirst.NativeInterface.V2
