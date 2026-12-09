module

public import JainFirst.Floer.ConsecutiveBlockCoreTreeReadback
public import JainFirst.Floer.ConsecutiveBlockCoreCovectorPullback
import all JainFirst.Floer.ProjectiveBlockHamiltonianModel
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveBlockInteriorHamiltonian
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative

/-! Compact smoothness and exact component values of the interior Hamiltonian model. -/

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
def covectorModel {M : Type} (η : ℂ → M → ℂ →L[ℝ] ℝ) (u : A) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  projectiveBlockCoreCovector η L.block id (fun p : A × ℂ ↦ W p.2) (u,z) x

private theorem regular_at_surface {z : ℂ} (hz : z ∈ d.surface) :
    BlockCoreProjectiveRegular L.block id (fun p : A × ℂ ↦ W p.2) (L.marks,z) := by
  have h := L.regular (W z) (outputHalfPlaneCoordinate_ne_mark d hz)
  exact ⟨h.radial_ne,h.last_ne_output,h.neighbor_ne,h.width_ne⟩

/-- Every compact subset of the observed surface admits a common tube of exact omission. -/
theorem exists_compact_discard (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ u ∈ closedBall L.marks ε,
      ∀ y : Fin n → ℝ, StrictMono y → (∀ j, u j = realBoundaryPoint (y j)) →
        ((∀ i, W z ≠ (y i : ℂ)) → ∀ B ∉ range L.block, blockMask y B (W z) = 0) ∧
        (∀ B ∉ (Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last)).map L.block,
          blockBodyWeight y B (W z) = 0) := by
  let S : Set (A × ℂ) := {p | ∀ y : Fin n → ℝ, StrictMono y → (∀ j, p.1 j = realBoundaryPoint (y j)) →
    ((∀ i, W p.2 ≠ (y i : ℂ)) → ∀ B ∉ range L.block, blockMask y B (W p.2) = 0) ∧
      (∀ B ∉ (Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last)).map L.block,
        blockBodyWeight y B (W p.2) = 0)}
  have hN (z : ℂ) (hz : z ∈ K) : S ∈ 𝓝 (L.marks,z) := by
    have hF : ContDiffAt ℝ ∞ W z :=
      contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ d) (z := id)
        contDiffAt_const contDiffAt_id (hKS hz)
    have hPr : ContinuousAt (Prod.snd : A × ℂ → ℂ) (L.marks,z) := continuousAt_snd
    have hW : ContinuousAt (W ∘ (Prod.snd : A × ℂ → ℂ)) (L.marks,z) := hF.continuousAt.comp hPr
    have hG : ContinuousAt (fun p : A × ℂ ↦ (p.1,W p.2)) (L.marks,z) :=
      continuousAt_fst.prodMk hW
    have hA (B : ConsecutiveMarkBlock n) :
        ∀ᶠ p : A × ℂ in 𝓝 (L.marks,z), B ∉ range L.block → ∀ y : Fin n → ℝ,
          StrictMono y → (∀ i, p.1 i = realBoundaryPoint (y i)) → W p.2 ≠ (y B.first : ℂ) →
            blockMask y B (W p.2) = 0 := by
      by_cases hB : B ∈ range L.block
      · exact Eventually.of_forall fun _ h ↦ (h hB).elim
      · exact (hG.eventually (L.angular_discard B hB (W z) (outputHalfPlaneCoordinate_ne_mark d (hKS hz)))).mono
          fun _ h _ ↦ h
    have hB (B : ConsecutiveMarkBlock n) :
        ∀ᶠ p : A × ℂ in 𝓝 (L.marks,z),
          B ∉ (Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last)).map L.block →
            ∀ y : Fin n → ℝ, StrictMono y → (∀ i, p.1 i = realBoundaryPoint (y i)) → blockBodyWeight y B (W p.2) = 0 := by
      by_cases hB : B ∈ (Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last)).map L.block
      · exact Eventually.of_forall fun _ h ↦ (h hB).elim
      · exact (hG.eventually (L.body_discard B hB (W z) (outputHalfPlaneCoordinate_ne_mark d (hKS hz)))).mono
          fun _ h _ ↦ h
    filter_upwards [eventually_all.2 hA,eventually_all.2 hB] with p hpA hpB
    exact fun y hy hU ↦ ⟨fun hNe B hB ↦ hpA B hB y hy hU (hNe B.first),fun B hB ↦ hpB B hB y hy hU⟩
  obtain ⟨ε,hε,hSub⟩ := exists_closedBall_prod_property (a := L.marks) (R := S) hK hN
  exact ⟨ε,hε,fun z hz u hu ↦ hSub (show (u,z) ∈ closedBall L.marks ε ×ˢ K from ⟨hu,hz⟩)⟩

set_option maxHeartbeats 1500000 in
/-- On the limiting mark vector, the model reads precisely the original component variation. -/
theorem covectorModel_limit {M : Type} (η : ℂ → M → ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    L.covectorModel η L.marks z x = blockCoreHamiltonian η d z x := by
  have hFree := projectiveBlockFreeWeight_readback L.block (finiteCoordinate d) L.marks (W z)
    (fun B ↦ L.angular_mask B (W z) (outputHalfPlaneCoordinate_ne_mark d hz B.first))
  have hCoord (B : ConsecutiveMarkBlock m) :
      (fun w : ℂ ↦ projectiveBlockCoreCoordinate L.marks (L.block B) (W w)) = blockCoreDomainCoordinate d B := by
    funext w
    exact L.core_coordinate B (W w)
  have hB (B : ConsecutiveMarkBlock m) (h : B.first = B.last) : blockBodyWeight (finiteCoordinate d) B (W z) = 0 := by
    unfold blockBodyWeight blockCoreCoordinate ConsecutiveMarkBlock.width
    simp only [h,sub_self,ofReal_zero,div_zero,blockCoreBump_zero,mul_zero]
  simp only [covectorModel,projectiveBlockCoreCovector,blockCoreHamiltonian,id_eq,hFree]
  congr 1
  let T (B : ConsecutiveMarkBlock m) : ℂ →L[ℝ] ℝ :=
    blockBodyWeight (finiteCoordinate d) B (W z) •
      (η (blockCoreDomainCoordinate d B z) x).comp (fderiv ℝ (blockCoreDomainCoordinate d B) z)
  calc
    _ = ∑ B ∈ Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last), T B := by
      apply Finset.sum_congr rfl
      intro B _
      have hAt : projectiveBlockCoreCoordinate L.marks (L.block B) (W z) = blockCoreDomainCoordinate d B z :=
        congrFun (hCoord B) z
      simp only [T,L.body_weight,coreSourceCovector,hAt,hCoord]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro B _ hBn
      have hEq : B.first = B.last := by
        by_contra hNe
        exact hBn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hNe⟩)
      dsimp only [T]
      rw [hB B hEq,zero_smul]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

set_option maxHeartbeats 1500000 in
/-- The same compact source tube works for all coefficient directions. -/
theorem covectorModel_compact_smooth (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2 v))
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v,
      ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
        (fun p : A × ℂ × M ↦ L.covectorModel η p.1 p.2.1 p.2.2 v)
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
  obtain ⟨ε,hε,hBall⟩ := exists_closedBall_prod_property (a := L.marks)
    (R := {p | BlockCoreProjectiveRegular L.block id G p}) hK (fun z hz ↦
      (L.regular_at_surface (hKS hz)).eventually continuousAt_id (hCont z hz))
  refine ⟨ε,hε,fun v p hp ↦ ?_⟩
  let j (p : A × ℂ × M) := ((p.1,p.2.1),p.2.2)
  have hj : ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) (𝓘(ℝ,A × ℂ).prod I) ∞ j :=
    (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)
  obtain ⟨U,hU,hpU,_,_,hSmooth⟩ := projectiveBlockCoreCovector_exists_open_smooth η hη L.block hS
    (U := univ) isOpen_univ hG contDiff_id.contDiffOn
    (show (p.1,p.2.1) ∈ S from ⟨mem_univ _,hSurf (hKS hp.2.1)⟩) (mem_univ _)
    (hBall ⟨hp.1,hp.2.1⟩)
  have hAt := (hSmooth v (j p) ⟨hpU,mem_univ _⟩).contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hpU,mem_univ _⟩)
  exact (hAt.comp p hj.contMDiffAt).contMDiffWithinAt

end JainFirst.NativeInterface.V2.ProjectiveCoreComponentLayout
