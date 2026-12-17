module

public import JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
public import JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineHamiltonianPlateaus

/-! Arity seeds preserve the original closed end charts and the full harmonic strip plateaus. -/

public noncomputable section

open Complex Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

local notation "R" => harmonicAffineEndRadii d hn
local notation "h₁" => Nat.le_trans (by decide : 1 ≤ 2) hn

/-- Every point of the full chosen harmonic half-strip has a unit angular weight. -/
theorem exists_blockMask_one_on_harmonicChart (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    ∃ B : ConsecutiveMarkBlock n,
      blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d (((R).chart i).toFun q)) = 1 := by
  have hz := ((R).chart i).mapsTo_surface hq
  cases i using Fin.cases with
  | zero =>
    have hE : (R).output ≤ ‖outputHalfPlaneCoordinate d (((R).chart 0).toFun q) - (affineOutputAnchor d h₁ : ℂ)‖ := by
      rw [(R).chart_apply 0 hq.2]
      exact (R).output_displacement hq
    exact ⟨ConsecutiveMarkBlock.entire h₁,blockMask_one_on_harmonicOutput d hn hz hE⟩
  | succ i =>
    have hE : ‖outputHalfPlaneCoordinate d (((R).chart i.succ).toFun q) - (finiteCoordinate d i : ℂ)‖ ≤ (R).input i := by
      rw [(R).chart_apply i.succ hq.2]
      exact (R).input_displacement i (by simpa only [i.succ_ne_zero,decide_false] using hq)
    exact ⟨ConsecutiveMarkBlock.singleton i,blockMask_one_on_harmonicInput d hn i hz hE⟩

variable {M : Type}

theorem blockSeedHamiltonian_zero_on_harmonicChart (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) :
    blockSeedHamiltonian r η d (((R).chart i).toFun q) x = 0 := by
  obtain ⟨B,hB⟩ := exists_blockMask_one_on_harmonicChart d hn i hq
  exact blockSeedHamiltonian_zero_of_unit_mask r η d _ x B hB

theorem blockSeedHamiltonian_zero_on_side (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain (n+1)) (i : Fin (n+2)) {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    blockSeedHamiltonian r η d z x = 0 := by
  have h := mem_image_of_mem (outputHalfPlaneCoordinate d) hz
  rw [outputHalfPlane_image_side] at h
  obtain ⟨a,_,ha⟩ := h
  have him : (outputHalfPlaneCoordinate d z).im = 0 := by rw [← ha,ofReal_im]
  have hWeight (B : ConsecutiveMarkBlock (n+1)) :
      blockSeedSelector r (finiteCoordinate d) B *
        blockExteriorWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) *
          blockCoreBump (blockCoreDomainCoordinate d B z) = 0 := by
    rw [mul_assoc]
    have hBody := blockBodyWeight_eq_zero_of_im_nonpos (B := B) (coordinate_strictMono d) him.le
    change blockExteriorWeight _ B _ * blockCoreBump (blockCoreDomainCoordinate d B z) = 0 at hBody
    rw [hBody,mul_zero]
  simp only [blockSeedHamiltonian,hWeight,zero_smul,Finset.sum_const_zero,smul_zero]

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

theorem hamiltonianPlateaus_of_add_seed (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (D F : PolygonData d form) (P : Fin (n+1) → StripData form)
    (hD : (R).HamiltonianPlateaus D P)
    (hF : ∀ z ∈ d.surface, ∀ x, F.hamiltonianForm z x = D.hamiltonianForm z x + blockSeedHamiltonian r η d z x) :
    (R).HamiltonianPlateaus F P where
  input i {z} hz hI x := by
    rw [hF z hz x,blockSeedHamiltonian_zero_of_unit_mask r η d z x _ (blockMask_one_on_harmonicInput d hn i hz hI),add_zero]
    exact hD.input i hz hI x
  output {z} hz hO x := by
    rw [hF z hz x,blockSeedHamiltonian_zero_of_unit_mask r η d z x _ (blockMask_one_on_harmonicOutput d hn hz hO),add_zero]
    exact hD.output hz hO x

end JainFirst.NativeInterface.V2
