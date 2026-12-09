module

public import JainFirst.Floer.ConsecutiveBlockSeedCovectors
public import JainFirst.Floer.PolygonHamiltonianDirection
import all JainFirst.Floer.Disc
import all JainFirst.Floer.UnaryStripPerturbations

/-! Every intrinsic smooth Hamiltonian test supported in the free source region admits
an isolated transverse seed in the actual nonlinear polygon equation. -/

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

set_option maxHeartbeats 1800000 in
/-- On the entire fixed polygon, the isolated seed applied to each transverse slot
equals the prescribed Hamiltonian test in the original source frame. -/
theorem exists_blockSeedHamiltonian_eq_transverse
    (a : ℂ → ℂ) (ha : ContDiffOn ℝ ∞ a openDisc)
    (haNe : ∀ z ∈ blockSeedFreeRegion d hn, a z ≠ 0)
    (H : ℂ → M → ℝ)
    (hH : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (uncurry H))
    (hSupport : tsupport (uncurry H) ⊆ blockSeedFreeRegion d hn ×ˢ (univ : Set M)) :
    ∃ η : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v)) ∧
      ∀ z ∈ d.surface, ∀ x v,
        blockSeedHamiltonian n η d z x v = sourceTransverseCovector (a z) v * H z x := by
  let K (z : ℂ) (x : M) := H z x • sourceTransverseCovector (a z)
  have hKod (v : ℂ) : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2 v) := by
    intro p
    by_cases hp : p ∈ tsupport (uncurry H)
    · have hpR := (hSupport hp).1
      have hpD := blockSeedFreeRegion_subset_openDisc d hn hpR
      have hA := (ha p.1 hpD).contDiffAt (Metric.isOpen_ball.mem_nhds hpD)
      have hF : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (v / a w).im) p.1 :=
        Complex.imCLM.contDiff.contDiffAt.comp p.1
          (UnaryStrip.contDiffAt_complex_div contDiffAt_const hA (haNe p.1 hpR))
      have hG := hF.contMDiffAt.comp p (contMDiffAt_fst (I := 𝓘(ℝ,ℂ)) (J := I))
      apply (hH.contMDiffAt.mul hG).congr_of_eventuallyEq
      exact Eventually.of_forall fun q ↦ by
        change K q.1 q.2 v = H q.1 q.2 * (v / a q.1).im
        simp only [K,smul_apply,smul_eq_mul,sourceTransverseCovector_apply,div_eq_mul_inv]
        rw [mul_comm (a q.1)⁻¹ v]
    · have hN : ∀ᶠ q in 𝓝 p, q ∉ tsupport (uncurry H) :=
        (isClosed_closure.isOpen_compl : IsOpen (tsupport (uncurry H))ᶜ).mem_nhds hp
      have hZero : ContMDiffAt (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun _ : ℂ × M ↦ (0 : ℝ)) p :=
        contMDiffAt_const
      apply hZero.congr_of_eventuallyEq
      filter_upwards [hN] with q hq
      have hZero : H q.1 q.2 = 0 := show (uncurry H) q = 0 from image_eq_zero_of_notMem_tsupport hq
      simp only [K,hZero,zero_smul,zero_apply]
  have hKSupp (z : ℂ) (hz : z ∉ blockSeedFreeRegion d hn) (x : M) : K z x = 0 := by
    have hNot : (z,x) ∉ tsupport (uncurry H) := fun hp ↦ hz (hSupport hp).1
    have hZero : H z x = 0 := show (uncurry H) (z,x) = 0 from image_eq_zero_of_notMem_tsupport hNot
    simp only [K,hZero,zero_smul]
  obtain ⟨η,hη,hRead⟩ := exists_blockSeedHamiltonian_eq_covector d hn K hKod hKSupp
  refine ⟨η,hη,fun z hz x v ↦ ?_⟩
  rw [hRead z hz x]
  exact mul_comm _ _

end JainFirst.NativeInterface.V2

