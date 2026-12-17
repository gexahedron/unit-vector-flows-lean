module

public import JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
public import JainFirst.Floer.ConsecutiveBlockCoreCalculus
public import JainFirst.Floer.MovingHamiltonianPullback
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! Joint smoothness of the actual arity-indexed parameters and the moving marked source. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

theorem blockSeedSelector_contDiffAt_of_strictMono {n : ℕ} (r : ℕ) (hr : 2 ≤ r)
    (B : ConsecutiveMarkBlock n) {x : Fin n → ℝ} (hx : StrictMono x) :
    ContDiffAt ℝ ∞ (fun y ↦ blockSeedSelector r y B) x := by
  by_cases hb : B.first = B.last
  · have hCard : (blockGapIndices B).card < r-1 := by
      rw [blockGapIndices_card,hb,Nat.sub_self]
      omega
    have he : (fun y ↦ blockSeedSelector r y B) = (fun _ : Fin n → ℝ ↦ 0) :=
      funext fun y ↦ blockSeedSelector_eq_zero_of_small r y B hCard
    rw [he]
    exact contDiffAt_const
  apply blockSeedSelector_contDiffAt r B
  exact sub_ne_zero.mpr (hx.injective.ne (Ne.symm hb))

variable {A E H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] {n : ℕ}

set_option maxHeartbeats 2600000 in
/-- Smoothness with a varying target direction and an actual moving marked body. -/
theorem blockSeedHamiltonian_moving_smooth (r : ℕ) (hr : 2 ≤ r)
    (η : A → ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ η p.1 p.2.1 p.2.2 v))
    {d : A → PolygonDomain n} {U : Set A} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ blockSeedHamiltonian r (η p.1) (d p.1) p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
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
  simp only [blockSeedHamiltonian,smul_apply,sum_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  apply (hFree.contMDiffOn.comp hPr.contMDiffOn hMap).mul
  apply contMDiffOn_finsetSum
  intro B _
  let g (p : A × ℂ) := blockCoreDomainCoordinate (d p.1) B p.2
  have hg (p : A × ℂ) (hp : p ∈ T) : ContDiffAt ℝ ∞ g p :=
    (blockCoreCoordinate_contDiffAt B (p := read p) (coordinate_strictMono (d p.1))).comp p (hRead p hp)
  have hW : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ blockSeedSelector r (read p).1 B *
      blockExteriorWeight (read p).1 B (read p).2 * blockCoreBump (g p)) T := by
    intro p hp
    have hCoord : ContDiffAt ℝ ∞ (fun p : A × ℂ ↦ (read p).1) p := contDiffAt_fst.comp p (hRead p hp)
    have hS₁ := (blockSeedSelector_contDiffAt_of_strictMono r hr B (x := (read p).1)
      (coordinate_strictMono (d p.1))).comp p hCoord
    have hS₂ := (blockExteriorWeight_contDiffAt B (p := read p) (coordinate_strictMono (d p.1))).comp p (hRead p hp)
    exact ((hS₁.mul hS₂).mul (blockCoreBump_contDiff.contDiffAt.comp p (hg p hp))).contDiffWithinAt
  have hPull := hamiltonianForm_movingPullback_smooth η (S := T) (D := univ) (fun w ↦ (hη w).contMDiffOn) hg
    (fun _ _ ↦ mem_univ _) v
  exact (hW.contMDiffOn.comp hPr.contMDiffOn hMap).mul hPull

end JainFirst.NativeInterface.V2
