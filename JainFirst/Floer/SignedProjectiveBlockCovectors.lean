module

public import JainFirst.Floer.AffineSourceNeckCovectors
public import JainFirst.Floer.ProjectiveBlockHamiltonianModel
import all JainFirst.Floer.ProjectiveBlockHamiltonianModel
import all JainFirst.Floer.AffineSourceNeckCovectors
import all JainFirst.Floer.ConsecutiveBlockHamiltonians

/-! Literal covector models for projective marks and signed affine source coordinates. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A E H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n m : ℕ}

/-- The actual angular covector term of one finite projective block. -/
def signedProjectiveBlockCovector (D : StripData form) (B : ConsecutiveMarkBlock n)
    (u : A → Fin n → ℂ) (F : A × ℂ → ℂ) (p : A × ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  projectiveBlockMask (u p.1) B (F p) •
    affineSourceCovector D F (fun a ↦ projectiveBlockCenter (u a) B) p x

set_option maxHeartbeats 1200000 in
theorem signedProjectiveBlockCovector_contMDiffAt_of_slitPlane (D : StripData form) (B : ConsecutiveMarkBlock n)
    {u : A → Fin n → ℂ} {F : A × ℂ → ℂ} {p : A × ℂ}
    (hu : ContDiffAt ℝ ∞ u p.1) (hF : ContDiffAt ℝ ∞ F p)
    (hFirst : u p.1 B.first ≠ 1) (hLast : u p.1 B.last ≠ 1)
    (hRad : ProjectiveBlock.radialDiff (F p) (u p.1 B.first) ≠ 0)
    (hNear : ∀ j, B.IsNeighbor j → u p.1 B.first ≠ u p.1 j)
    (hBranch : -Complex.I * (F p - (projectiveBlockCenter (u p.1) B : ℂ)) ∈ Complex.slitPlane)
    (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (A × ℂ) × M ↦ signedProjectiveBlockCovector D B u F q.1 q.2 v) (p,x) := by
  let pair (q : A × ℂ) := (u q.1,F q)
  have hPair : ContDiffAt ℝ ∞ pair p :=
    (hu.comp p (f := Prod.fst) contDiffAt_fst).prodMk hF
  have hMask : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ projectiveBlockMask (u q.1) B (F q)) p :=
    (projectiveBlockMask_contDiffAt B (p := pair p) hRad hLast hNear).comp p (f := pair) hPair
  have hc : ContDiffAt ℝ ∞ (fun s ↦ projectiveBlockCenter (u s) B) p.1 :=
    (projectiveBlockCenter_contDiffAt B hFirst).comp p.1 (f := u) hu
  have hs := affineSourceCovector_contMDiffAt_of_slitPlane D hF hc hBranch x v
  have hWeight := hMask.contMDiffAt.comp (p,x) (contMDiffAt_fst (I := 𝓘(ℝ,A × ℂ)) (J := I))
  exact (hWeight.mul hs).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

set_option maxHeartbeats 1300000 in
/-- On a positive fibre, the signed covector term is exactly the pullback of
the actual parent block term by the selected disc embedding. -/
theorem signedProjectiveBlockCovector_eq_pullback
    (D : StripData form) (d : PolygonDomain m) (p : PolygonDomain n) (B : ConsecutiveMarkBlock n)
    (g : DiscAutomorphism) {u : A → Fin n → ℂ} {F : A × ℂ → ℂ} {q : A × ℂ}
    (hu : ContDiffAt ℝ ∞ u q.1) (hF : ContDiffAt ℝ ∞ F q)
    (hz : q.2 ∈ d.surface) (hp : g.toFun q.2 ∈ p.surface)
    (y : Fin n → ℝ) (hy : StrictMono y)
    (huReal : ∀ j, u q.1 j = realBoundaryPoint (y j))
    {a b : ℝ} (ha : 0 < a)
    (hW : ∀ᶠ z in 𝓝[d.surface] q.2, outputHalfPlaneCoordinate p (g.toFun z) =
      (a : ℂ) * F (q.1,z) + (b : ℂ))
    (hCenter : ∀ i, finiteCoordinate p i = a * y i + b) (x : M) :
    (blockMask (finiteCoordinate p) B (outputHalfPlaneCoordinate p (g.toFun q.2)) •
      affineNeckCovector D.hamiltonian p B.first (g.toFun q.2) x).comp
        (fderivWithin ℝ g.toFun closedDisc q.2) = signedProjectiveBlockCovector D B u F q x := by
  have hWz := mem_of_mem_nhdsWithin hz hW
  have hNe : F q ≠ (y B.first : ℂ) := by
    intro he
    apply outputHalfPlaneCoordinate_ne_mark p hp B.first
    rw [hWz,Prod.eta,he,hCenter B.first]
    push_cast
    rfl
  have hI' := outputHalfPlaneCoordinate_im_nonneg p hp
  rw [hWz,Prod.eta] at hI'
  have hMul : 0 ≤ a * (F q).im := by
    simpa only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using hI'
  have hI : 0 ≤ (F q).im := (mul_nonneg_iff_of_pos_left ha).mp hMul
  let c (s : A) := projectiveBlockCenter (u s) B
  have hcEq : c q.1 = y B.first := projectiveBlockCenter_of_first (huReal B.first)
  have hc : ContDiffAt ℝ ∞ c q.1 :=
    (projectiveBlockCenter_contDiffAt B (by rw [huReal]; exact realBoundaryPoint_ne_one _)).comp q.1 (f := u) hu
  have hcNe : F q ≠ (c q.1 : ℂ) := by rwa [hcEq]
  let time (z : ℂ) := affineSourceTime F c (q.1,z)
  have hT : (affineNeckTime p B.first ∘ g.toFun) =ᶠ[𝓝[d.surface] q.2] time := by
    filter_upwards [hW] with z hs
    change affineNeckTime p B.first (g.toFun z) = (stripLog (F (q.1,z) - (c q.1 : ℂ))).im
    rw [hcEq]
    exact affineNeckTime_eq_stripLog_of_posAffine p B.first _ _ ha hs (hCenter B.first)
  have hTAt : ContDiffAt ℝ ∞ time q.2 :=
    (affineSourceTime_contDiffAt hF hc hI hcNe).comp q.2
      (f := fun z ↦ (q.1,z)) ((contDiffAt_const (c := q.1)).prodMk contDiffAt_id)
  have hCov := affineNeckCovector_pullback_of_sourceTime D d p B.first g hz hp hT
    (hTAt.differentiableAt (by simp)) x
  have hMask :
      blockMask (finiteCoordinate p) B (outputHalfPlaneCoordinate p (g.toFun q.2)) =
        projectiveBlockMask (u q.1) B (F q) := by
    rw [show finiteCoordinate p = fun i ↦ a * y i + b from funext hCenter,hWz,Prod.eta,
      blockMask_affine _ _ _ ha _,funext huReal]
    exact (projectiveBlockMask_real y B (F q) hy hNe).symm
  ext v
  have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hCov
  simp only [ContinuousLinearMap.comp_apply,smul_apply] at h ⊢
  rw [hMask,h]
  rfl

set_option maxHeartbeats 1750000 in
/-- Summing the exact positive pullbacks retains precisely the blocks in the
given cluster embedding once every other actual mask is zero. -/
theorem signedProjectiveBlockCovectorSum_eq_pullback {O ι : Type} [Fintype ι]
    (P : O → O → StripData form) (X : Fin (n+1) → O) (e : ι ↪ ConsecutiveMarkBlock n)
    (d : PolygonDomain m) (p : PolygonDomain n)
    (g : DiscAutomorphism) {u : A → Fin n → ℂ} {F : A × ℂ → ℂ} {q : A × ℂ}
    (hu : ContDiffAt ℝ ∞ u q.1) (hF : ContDiffAt ℝ ∞ F q)
    (hz : q.2 ∈ d.surface) (hp : g.toFun q.2 ∈ p.surface)
    (y : Fin n → ℝ) (hy : StrictMono y) (huReal : ∀ j, u q.1 j = realBoundaryPoint (y j))
    {a b : ℝ} (ha : 0 < a)
    (hW : ∀ᶠ z in 𝓝[d.surface] q.2, outputHalfPlaneCoordinate p (g.toFun z) =
      (a : ℂ) * F (q.1,z) + (b : ℂ))
    (hCenter : ∀ i, finiteCoordinate p i = a * y i + b)
    (hVan : ∀ B, B ∉ range e → blockMask y B (F q) = 0) (x : M) :
    (blockHamiltonianForm P X p (g.toFun q.2) x).comp
      (fderivWithin ℝ g.toFun closedDisc q.2) =
        ∑ i : ι, signedProjectiveBlockCovector (blockPairData P X (e i)) (e i) u F q x := by
  classical
  let M (B : ConsecutiveMarkBlock n) :=
    (blockMask (finiteCoordinate p) B (outputHalfPlaneCoordinate p (g.toFun q.2)) •
      affineNeckCovector (blockPairData P X B).hamiltonian p B.first (g.toFun q.2) x).comp
        (fderivWithin ℝ g.toFun closedDisc q.2)
  have hZ (B : ConsecutiveMarkBlock n) (hB : B ∉ range e) : M B = 0 := by
    have hWz := mem_of_mem_nhdsWithin hz hW
    dsimp only [M]
    rw [show finiteCoordinate p = fun i ↦ a * y i + b from funext hCenter,hWz,Prod.eta,
      blockMask_affine _ _ _ ha _,hVan B hB,zero_smul,ContinuousLinearMap.zero_comp]
  calc
    _ = ∑ B, M B := by
      ext v
      simp only [blockHamiltonianForm,M,ContinuousLinearMap.comp_apply,sum_apply]
    _ = ∑ i, M (e i) := by
      symm
      calc
        (∑ i, M (e i)) = ∑ B ∈ Finset.univ.map e, M B :=
          (Finset.sum_map Finset.univ e M).symm
        _ = ∑ B, M B := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro B _ hB
          apply hZ B
          rintro ⟨i,rfl⟩
          exact hB (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    _ = _ := Finset.sum_congr rfl fun i _ ↦ signedProjectiveBlockCovector_eq_pullback
      (blockPairData P X (e i)) d p (e i) g hu hF hz hp y hy huReal ha hW hCenter x

end JainFirst.NativeInterface.V2
