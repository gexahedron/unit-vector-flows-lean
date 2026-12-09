module

public import JainFirst.Floer.ConsecutiveBlockCoreCompactModels
public import JainFirst.Floer.ConsecutiveBlockSeedCovectorPullback
import all JainFirst.Floer.ConsecutiveBlockCoreCompactModels
import all JainFirst.Floer.ConsecutiveBlockSeedCovectorModels
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ProjectiveBlockHamiltonianModel
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveBlockInteriorHamiltonian
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative

/-! Compact smoothness and exact component values of the arity-dependent Hamiltonian model. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.ProjectiveCoreComponentLayout

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ} {ds : ℕ → PolygonDomain n} {d : PolygonDomain m} {φ : ℕ → DiscAutomorphism}
  (L : ProjectiveCoreComponentLayout ds d φ)

local notation "A" => Fin n → ℂ
local notation "W" => outputHalfPlaneCoordinate d

/-- The pulled core covector in one fixed observed source frame. -/
def seedCovectorModel {M : Type} (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ) (u : A) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  projectiveBlockSeedCovector seed η L.block id (fun p : A × ℂ ↦ W p.2) (u,z) x

set_option maxHeartbeats 1500000 in
/-- On the limiting mark vector, the model reads precisely the original component variation. -/
theorem seedCovectorModel_limit {M : Type} (seed : ℕ)
    (hSeed : ∀ B, projectiveBlockSeedSelector seed (L.block B) L.marks = blockSeedSelector seed (finiteCoordinate d) B)
    (η : ℂ → M → ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    L.seedCovectorModel seed η L.marks z x = blockSeedHamiltonian seed η d z x := by
  have hFree := projectiveBlockFreeWeight_readback L.block (finiteCoordinate d) L.marks (W z)
    (fun B ↦ L.angular_mask B (W z) (outputHalfPlaneCoordinate_ne_mark d hz B.first))
  have hCoord (B : ConsecutiveMarkBlock m) :
      (fun w : ℂ ↦ projectiveBlockCoreCoordinate L.marks (L.block B) (W w)) = blockCoreDomainCoordinate d B := by
    funext w
    exact L.core_coordinate B (W w)
  have hB (B : ConsecutiveMarkBlock m) (h : B.first = B.last) : blockBodyWeight (finiteCoordinate d) B (W z) = 0 := by
    unfold blockBodyWeight blockCoreCoordinate ConsecutiveMarkBlock.width
    simp only [h,sub_self,ofReal_zero,div_zero,blockCoreBump_zero,mul_zero]
  simp only [seedCovectorModel,projectiveBlockSeedCovector,blockSeedHamiltonian,id_eq,hFree]
  congr 1
  let T (B : ConsecutiveMarkBlock m) : ℂ →L[ℝ] ℝ :=
    (blockSeedSelector seed (finiteCoordinate d) B * blockBodyWeight (finiteCoordinate d) B (W z)) •
      (η (blockCoreDomainCoordinate d B z) x).comp (fderiv ℝ (blockCoreDomainCoordinate d B) z)
  calc
    _ = ∑ B ∈ Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last), T B := by
      apply Finset.sum_congr rfl
      intro B _
      have hAt : projectiveBlockCoreCoordinate L.marks (L.block B) (W z) = blockCoreDomainCoordinate d B z :=
        congrFun (hCoord B) z
      simp only [T,L.body_weight,hSeed,coreSourceCovector,hAt,hCoord]
    _ = ∑ B : ConsecutiveMarkBlock m, T B := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro B _ hBn
      have hEq : B.first = B.last := by
        by_contra hNe
        exact hBn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hNe⟩)
      dsimp only [T]
      rw [hB B hEq,mul_zero,zero_smul]
    _ = _ := by simp only [T,blockBodyWeight,mul_assoc,blockCoreDomainCoordinate]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

set_option maxHeartbeats 1500000 in
/-- The same compact source tube works for all coefficient directions. -/
theorem seedCovectorModel_compact_smooth (seed : ℕ)
    (hSeed : ∀ B, B.first ≠ B.last → BlockSeedProjectiveRegular (L.block B) L.marks) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2 v))
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v,
      ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
        (fun p : A × ℂ × M ↦ L.seedCovectorModel seed η p.1 p.2.1 p.2.2 v)
        (closedBall L.marks ε ×ˢ (K ×ˢ univ)) := by
  let V : Set ℂ := {z | (outputFrame d).toFun z ≠ 1}
  let S := (univ : Set A) ×ˢ V
  let G (p : A × ℂ) := W p.2
  have hV : IsOpen V := isOpen_ne_fun (DomainTree.outputFrame_toFun_continuous d) continuous_const
  have hS : IsOpen S := isOpen_univ.prod hV
  have hSurf : d.surface ⊆ V := fun _ hz ↦ (DomainTree.outputFrame_on_surface hz).2
  have hG₀ {z : ℂ} (hz : z ∈ V) : ContDiffAt ℝ ∞ W z := by
    have he : (outputFrame d).toFun = fun y ↦ (d.puncture 0)⁻¹ * y :=
      funext (DomainTree.outputFrame_toFun_eq d)
    have hW : ContDiffAt ℝ ∞ (outputFrame d).toFun z := by
      rw [he]
      exact contDiffAt_const.mul contDiffAt_id
    exact (contDiffAt_inverseCayley hz).comp z hW
  have hG : ContDiffOn ℝ ∞ G S := fun p hp ↦ ((hG₀ hp.2).comp p contDiffAt_snd).contDiffWithinAt
  have hCont (z : ℂ) (hz : z ∈ K) : ContinuousAt G (L.marks,z) := by
    change ContinuousAt (W ∘ (Prod.snd : A × ℂ → ℂ)) (L.marks,z)
    have hP : ContinuousAt (Prod.snd : A × ℂ → ℂ) (L.marks,z) := continuousAt_snd
    exact (hG₀ (hSurf (hKS hz))).continuousAt.comp hP
  have hN (z : ℂ) (hz : z ∈ K) : ∀ᶠ p : A × ℂ in 𝓝 (L.marks,z),
      BlockCoreProjectiveRegular L.block id G p ∧
        ∀ B : ConsecutiveMarkBlock m, B.first ≠ B.last → BlockSeedProjectiveRegular (L.block B) p.1 := by
    have hSeedE (B : ConsecutiveMarkBlock m) : ∀ᶠ p : A × ℂ in 𝓝 (L.marks,z),
        B.first ≠ B.last → BlockSeedProjectiveRegular (L.block B) p.1 := by
      by_cases hB : B.first ≠ B.last
      · exact (continuousAt_fst.eventually (hSeed B hB).eventually).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hB h).elim
    exact ((L.regular_at_surface (hKS hz)).eventually continuousAt_id (hCont z hz)).and
      (eventually_all.2 hSeedE)
  obtain ⟨ε,hε,hBall⟩ := exists_closedBall_prod_property (a := L.marks)
    (R := {p : A × ℂ | BlockCoreProjectiveRegular L.block id G p ∧
        ∀ B : ConsecutiveMarkBlock m, B.first ≠ B.last → BlockSeedProjectiveRegular (L.block B) p.1}) hK hN
  refine ⟨ε,hε,fun v p hp ↦ ?_⟩
  let j (p : A × ℂ × M) := ((p.1,p.2.1),p.2.2)
  have hj : ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) (𝓘(ℝ,A × ℂ).prod I) ∞ j :=
    (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)
  obtain ⟨U,hU,hpU,_,_,hSmooth⟩ := projectiveBlockSeedCovector_exists_open_smooth seed η hη L.block hS
    (U := univ) isOpen_univ hG contDiff_id.contDiffOn
    (show (p.1,p.2.1) ∈ S from ⟨mem_univ _,hSurf (hKS hp.2.1)⟩) (mem_univ _)
    (hBall ⟨hp.1,hp.2.1⟩).1 (hBall ⟨hp.1,hp.2.1⟩).2
  have hAt := (hSmooth v (j p) ⟨hpU,mem_univ _⟩).contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hpU,mem_univ _⟩)
  exact (hAt.comp p hj.contMDiffAt).contMDiffWithinAt

end JainFirst.NativeInterface.V2.ProjectiveCoreComponentLayout
