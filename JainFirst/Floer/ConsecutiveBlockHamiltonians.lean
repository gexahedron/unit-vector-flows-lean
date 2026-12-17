module

public import JainFirst.Floer.ConsecutiveMarkBlockMasks
public import JainFirst.Floer.AffineMovingPreparedStructures
public import JainFirst.Floer.AffineHamiltonianPlateaus
public import JainFirst.Floer.AffineHarmonicNormalization
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.AffinePreparedHamiltonianBoundary

/-! Hamiltonian covectors obtained from every consecutive block of actual marked inputs. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {m n : ℕ}

/-- The ordered pair at both sides of the entire block. -/
def blockPairData (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (B : ConsecutiveMarkBlock n) : StripData form :=
  P (X B.first.castSucc) (X B.last.succ)

/-- A Hamiltonian one-form on an actual marked polygon using the finite block masks. -/
def blockHamiltonianForm (P : O → O → StripData form) (X : Fin (n + 1) → O) (d : PolygonDomain n)
    (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  ∑ B : ConsecutiveMarkBlock n,
    blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) •
      affineNeckCovector (blockPairData P X B).hamiltonian d B.first z x

set_option maxHeartbeats 800000 in
/-- The actual block one-form and its coefficients are jointly smooth on the
moving surface for every smooth marked family, including relative sides. -/
theorem blockHamiltonianForm_family_smooth (P : O → O → StripData form) (X : Fin (n + 1) → O)
    {d : (Fin m → ℝ) → PolygonDomain n} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,Fin m → ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : (Fin m → ℝ) × ℂ × M ↦ blockHamiltonianForm P X (d p.1) p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
  let A := Fin m → ℝ
  let S : Set (A × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
  let T : Set (A × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ (d p.1).surface}
  let Q := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  let projectSource (p : A × ℂ × M) : A × ℂ := (p.1,p.2.1)
  have hProject : ContMDiff Q 𝓘(ℝ,A × ℂ) ∞ projectSource :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hMap : MapsTo projectSource S T := fun _ hp ↦ hp
  have hAngle (p : A × ℂ) (hp : p ∈ T) :
      ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (d q.1).angle) p :=
    ((hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst
  simp only [blockHamiltonianForm,sum_apply,smul_apply,smul_eq_mul]
  apply contMDiffOn_finsetSum
  intro B _
  let i := B.first
  let D := blockPairData P X B
  have hMask : ContDiffOn ℝ ∞
      (fun p : A × ℂ ↦ blockMask (finiteCoordinate (d p.1)) B (outputHalfPlaneCoordinate (d p.1) p.2)) T := by
    intro p hp
    let F (q : A × ℂ) := (finiteCoordinate (d q.1), outputHalfPlaneCoordinate (d q.1) q.2)
    have hF : ContDiffAt ℝ ∞ F p :=
      (contDiffAt_pi.mpr fun j ↦ contDiffAt_finiteCoordinate (d := d ∘ Prod.fst) (hAngle p hp) j).prodMk
        (contDiffAt_outputHalfPlaneCoordinate (d := d ∘ Prod.fst) (hAngle p hp) contDiffAt_snd hp.2)
    exact ((blockMask_contDiffAt B (p := F p) (coordinate_strictMono (d p.1))
      (outputHalfPlaneCoordinate_ne_mark (d p.1) hp.2 i)).comp p hF).contDiffWithinAt
  have hTime : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ affineNeckTime (d p.1) i p.2) T := by
    intro p hp
    exact (affineNeckTime_contDiffAt_comp (d := d ∘ Prod.fst) (hAngle p hp) contDiffAt_snd hp.2 i).contDiffWithinAt
  have hDt : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ fderiv ℝ (affineNeckTime (d p.1) i) p.2 v) T := by
    intro p hp
    exact ((affineNeckTime_differential_contDiffAt_comp (d := d ∘ Prod.fst) (hAngle p hp)
      contDiffAt_snd hp.2 i).clm_apply contDiffAt_const).contDiffWithinAt
  have hPair : ContMDiffOn Q (𝓘(ℝ).prod I) ∞
      (fun p : A × ℂ × M ↦ (affineNeckTime (d p.1) i p.2.1,p.2.2)) S :=
    (hTime.contMDiffOn.comp hProject.contMDiffOn hMap).prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn
  have hD : ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ affineNeckCovector D.hamiltonian (d p.1) i p.2.1 p.2.2 v) S := by
    refine ((D.hamiltonian.contMDiff.comp_contMDiffOn hPair).mul
      (hDt.contMDiffOn.comp hProject.contMDiffOn hMap)).congr ?_
    intro p _
    change affineNeckCovector D.hamiltonian (d p.1) i p.2.1 p.2.2 v =
      D.hamiltonian (affineNeckTime (d p.1) i p.2.1,p.2.2) * fderiv ℝ (affineNeckTime (d p.1) i) p.2.1 v
    rw [affineNeckCovector,smul_apply,smul_eq_mul]
  exact (hMask.contMDiffOn.comp hProject.contMDiffOn hMap).mul hD

/-- Every summand already vanishes on the actual boundary tangent. -/
theorem blockHamiltonianForm_zeroBoundary (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) (x : M) :
    blockHamiltonianForm P X d z x (Complex.I * z) = 0 := by
  simp only [blockHamiltonianForm,sum_apply,smul_apply,affineNeckCovector,
    affineNeckTime_tangent _ hz hb,smul_zero,Finset.sum_const_zero]

/-- When the selected block alone has unit weight, its actual neck form is the result. -/
theorem blockHamiltonianForm_eq_neck (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (d : PolygonDomain n) (B : ConsecutiveMarkBlock n) (z : ℂ) (x : M)
    (hB : blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1)
    (hZero : ∀ C, C ≠ B → blockMask (finiteCoordinate d) C (outputHalfPlaneCoordinate d z) = 0) :
    blockHamiltonianForm P X d z x = affineNeckCovector (blockPairData P X B).hamiltonian d B.first z x := by
  classical
  unfold blockHamiltonianForm
  rw [Finset.sum_eq_single B]
  · rw [hB,one_smul]
  · intro C _ hC
    rw [hZero C hC,zero_smul]
  · simp

/-- Stable normalization is exactly affine in the two marked output frames. -/
theorem stableNormalizer_outputHalfPlaneCoordinate_affine (d : PolygonDomain n) (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ d.surface) :
    let D := (stableNormalizedDomain hn d).val
    let A := stableNormalizationAffine d hn
    outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) =
      (A.scale : ℂ) * outputHalfPlaneCoordinate d z + (A.offset : ℂ) := by
  intro D A
  let i : Fin n := ⟨0,by omega⟩
  have h := stableNormalizer_markedDisplacement_vector d hn i hz
  have hC := stableNormalizationAffine_finiteCoordinate d hn i
  change outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) - (finiteCoordinate D i : ℂ) =
    (A.scale : ℂ) * (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)) at h
  calc
    _ = (outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) - (finiteCoordinate D i : ℂ)) +
        (finiteCoordinate D i : ℂ) := (sub_add_cancel _ _).symm
    _ = _ := by rw [h,hC]; push_cast; ring

/-- The complete block Hamiltonian transports exactly by the marked stable normalizer. -/
theorem blockHamiltonianForm_stableNormalizer_pullback
    (P : O → O → StripData form) (X : Fin (n + 1) → O) (d : PolygonDomain n) (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    let D := (stableNormalizedDomain hn d).val
    let f := stableNormalizer hn d
    (blockHamiltonianForm P X D (f.toFun z) x).comp (fderivWithin ℝ f.toFun closedDisc z) =
      blockHamiltonianForm P X d z x := by
  intro D f
  let A := stableNormalizationAffine d hn
  have hMask (B : ConsecutiveMarkBlock n) :
      blockMask (finiteCoordinate D) B (outputHalfPlaneCoordinate D (f.toFun z)) =
        blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) := by
    have hCoordinates : finiteCoordinate D = fun i ↦ A.scale * finiteCoordinate d i + A.offset :=
      funext (stableNormalizationAffine_finiteCoordinate d hn)
    rw [hCoordinates,stableNormalizer_outputHalfPlaneCoordinate_affine d hn hz]
    exact blockMask_affine _ _ _ A.scale_pos _
  ext v
  have hCov (B : ConsecutiveMarkBlock n) : affineNeckCovector (blockPairData P X B).hamiltonian D B.first
      (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v) =
        affineNeckCovector (blockPairData P X B).hamiltonian d B.first z x v :=
    congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K v)
      (affineNeckCovector_pullback_of_marked _ d D B.first B.first f (stableNormalizer_puncture hn d 0)
        (stableNormalizer_puncture hn d B.first.succ) hz x)
  simp only [blockHamiltonianForm,ContinuousLinearMap.comp_apply,sum_apply,smul_apply,hMask,hCov]

end JainFirst.NativeInterface.V2
