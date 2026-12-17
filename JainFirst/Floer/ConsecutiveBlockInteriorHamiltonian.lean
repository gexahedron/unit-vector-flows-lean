module

public import JainFirst.Floer.ConsecutiveBlockCoreCalculus
public import JainFirst.Floer.ConsecutiveBlockHamiltonians
public import JainFirst.Floer.MovingHamiltonianPullback
public import JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! Actual Hamiltonian directions supported away from the required strip plateaus. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {M : Type} {n : ℕ}

/-- The rescaled complex coordinate of a block on the actual marked disc. -/
def blockCoreDomainCoordinate (d : PolygonDomain n) (B : ConsecutiveMarkBlock n) (z : ℂ) : ℂ :=
  blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z)

/-- A direction adds a single arbitrary covector field in each active block's rescaled frame. -/
def blockCoreHamiltonian (η : ℂ → M → ℂ →L[ℝ] ℝ) (d : PolygonDomain n) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let y := finiteCoordinate d
  let w := outputHalfPlaneCoordinate d z
  blockFreeWeight y w • ∑ B : ConsecutiveMarkBlock n,
    (blockExteriorWeight y B w * blockCoreBump (blockCoreDomainCoordinate d B z)) •
      (η (blockCoreDomainCoordinate d B z) x).comp (fderiv ℝ (blockCoreDomainCoordinate d B) z)

theorem blockCoreHamiltonian_zero_of_unit_mask (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (z : ℂ) (x : M) (B : ConsecutiveMarkBlock n)
    (hB : blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1) :
    blockCoreHamiltonian η d z x = 0 := by
  simp only [blockCoreHamiltonian,blockFreeWeight_eq_zero B hB,zero_smul]

/-- In the inner core the large block acts by the literal pullback of the freely supplied field. -/
theorem blockCoreHamiltonian_eq_on_entireBlockCore (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (hn : 1 ≤ n) (z : ℂ) (x : M)
    (hWidth : 0 < (ConsecutiveMarkBlock.entire hn).width (finiteCoordinate d))
    (hz : outputHalfPlaneCoordinate d z ∈ entireBlockCore hn (finiteCoordinate d))
    (hNear : ‖blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire hn) z - Complex.I‖ ≤ 1 / 8) :
    let B := ConsecutiveMarkBlock.entire hn
    blockCoreHamiltonian η d z x =
      (η (blockCoreDomainCoordinate d B z) x).comp (fderiv ℝ (blockCoreDomainCoordinate d B) z) := by
  intro B
  dsimp only [blockCoreHamiltonian]
  rw [blockFreeWeight_one_on_entireBlockCore hn _ (coordinate_strictMono d) hWidth hz,one_smul]
  rw [Finset.sum_eq_single B]
  · rw [blockExteriorWeight_entire hn,blockCoreBump_one hNear,one_mul,one_smul]
  · intro C _ hC
    rw [blockExteriorWeight_zero_on_entireBlockCore hn _ (coordinate_strictMono d) hWidth hz C hC,
      zero_mul,zero_smul]
  · simp

private theorem outputHalfPlaneCoordinate_im_zero_of_side (d : PolygonDomain (n+1))
    (i : Fin (n+1+1)) {z : ℂ} (hz : z ∈ d.side i) : (outputHalfPlaneCoordinate d z).im = 0 := by
  have h := mem_image_of_mem (outputHalfPlaneCoordinate d) hz
  rw [outputHalfPlane_image_side] at h
  obtain ⟨a,_,ha⟩ := h
  rw [← ha,ofReal_im]

/-- The added covector vanishes on each actual labelled side. -/
theorem blockCoreHamiltonian_zero_on_side (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain (n+1)) (i : Fin (n+1+1)) {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    blockCoreHamiltonian η d z x = 0 := by
  have hIm := outputHalfPlaneCoordinate_im_zero_of_side d i hz
  have hB (B : ConsecutiveMarkBlock (n+1)) : (blockCoreDomainCoordinate d B z).im = 0 := by
    simp [blockCoreDomainCoordinate,blockCoreCoordinate,div_eq_mul_inv,← ofReal_inv,mul_im,sub_im,hIm]
  simp only [blockCoreHamiltonian,blockCoreBump_eq_zero_of_im_zero (hB _),mul_zero,zero_smul,
    Finset.sum_const_zero,smul_zero]

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

set_option maxHeartbeats 1300000 in
/-- The coefficient is jointly smooth in the source body on the literal moving surface. -/
theorem blockCoreHamiltonian_family_smooth
    (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v))
    {m : ℕ} {d : (Fin m → ℝ) → PolygonDomain n} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,Fin m → ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : (Fin m → ℝ) × ℂ × M ↦ blockCoreHamiltonian η (d p.1) p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
  let A := Fin m → ℝ
  let T : Set (A × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ (d p.1).surface}
  let S : Set (A × ℂ × M) := {p | (p.1,p.2.1) ∈ T}
  let Q := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  let pr (p : A × ℂ × M) := (p.1,p.2.1)
  let read (p : A × ℂ) := (finiteCoordinate (d p.1),outputHalfPlaneCoordinate (d p.1) p.2)
  have hPr : ContMDiff Q 𝓘(ℝ,A × ℂ) ∞ pr := contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hMap : MapsTo pr S T := fun _ h ↦ h
  have hRead (p : A × ℂ) (hp : p ∈ T) : ContDiffAt ℝ ∞ read p := by
    have hAngle := (((hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst)
    exact (contDiffAt_pi.mpr fun i ↦ contDiffAt_finiteCoordinate (d := d ∘ Prod.fst) hAngle i).prodMk
      (contDiffAt_outputHalfPlaneCoordinate (d := d ∘ Prod.fst) hAngle contDiffAt_snd hp.2)
  have hFree : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ blockFreeWeight (read p).1 (read p).2) T := by
    intro p hp
    exact ((blockFreeWeight_contDiffAt (p := read p) (coordinate_strictMono (d p.1))
      (fun i ↦ outputHalfPlaneCoordinate_ne_mark (d p.1) hp.2 i)).comp p (hRead p hp)).contDiffWithinAt
  have hK (v' : ℂ) : ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ η p.2.1 p.2.2 v') {p | (p.1,p.2.1) ∈ (univ : Set (A × ℂ))} :=
    ((hη v').comp contMDiff_snd).contMDiffOn
  simp only [blockCoreHamiltonian,smul_apply,sum_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  apply (hFree.contMDiffOn.comp hPr.contMDiffOn hMap).mul
  apply contMDiffOn_finsetSum
  intro B _
  let g (p : A × ℂ) := blockCoreDomainCoordinate (d p.1) B p.2
  have hg (p : A × ℂ) (hp : p ∈ T) : ContDiffAt ℝ ∞ g p :=
    (blockCoreCoordinate_contDiffAt B (p := read p) (coordinate_strictMono (d p.1))).comp p (hRead p hp)
  have hW : ContDiffOn ℝ ∞
      (fun p : A × ℂ ↦ blockExteriorWeight (read p).1 B (read p).2 * blockCoreBump (g p)) T := by
    intro p hp
    exact (((blockExteriorWeight_contDiffAt B (p := read p) (coordinate_strictMono (d p.1))).comp p (hRead p hp)).mul
      (blockCoreBump_contDiff.contDiffAt.comp p (hg p hp))).contDiffWithinAt
  have hPull := hamiltonianForm_movingPullback_smooth (fun _ : A ↦ η) (S := T) (D := univ) hK hg
    (fun _ _ ↦ mem_univ _) v
  exact (hW.contMDiffOn.comp hPr.contMDiffOn hMap).mul hPull

end JainFirst.NativeInterface.V2
