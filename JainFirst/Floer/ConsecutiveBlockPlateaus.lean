module

public import JainFirst.Floer.ConsecutiveBlockHamiltonians
public import JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice

/-! The singleton and full blocks give the actual harmonic end plateaus. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace ConsecutiveMarkBlock

variable {n : ℕ}

def singleton (i : Fin n) : ConsecutiveMarkBlock n := ⟨(i,i),le_rfl⟩

@[simp] theorem singleton_first (i : Fin n) : (singleton i).first = i := by
  unfold singleton first
  rfl

@[simp] theorem singleton_last (i : Fin n) : (singleton i).last = i := by
  unfold singleton last
  rfl

def entire (hn : 1 ≤ n) : ConsecutiveMarkBlock n :=
  ⟨(⟨0,by omega⟩,⟨n-1,by omega⟩),by change 0 ≤ n-1; omega⟩

@[simp] theorem entire_first (hn : 1 ≤ n) : (entire hn).first = (⟨0,hn⟩ : Fin n) := by
  unfold entire first
  rfl

@[simp] theorem entire_first_castSucc (hn : 1 ≤ n) : (entire hn).first.castSucc = (0 : Fin (n + 1)) := by
  apply Fin.ext
  simp only [entire_first,Fin.val_castSucc,Fin.val_zero]

@[simp] theorem entire_last_succ (hn : 1 ≤ n) : (entire hn).last.succ = Fin.last n := by
  apply Fin.ext
  change n - 1 + 1 = n
  omega

theorem entire_no_neighbors (hn : 1 ≤ n) {j : Fin n} :
    ¬ (entire hn).IsNeighbor j := by
  intro h
  have hl : (entire hn).leftNeighbor = none :=
    (entire hn).leftNeighbor_eq_none (congrArg Fin.val (entire_first hn))
  have hr : (entire hn).rightNeighbor = none :=
    (entire hn).rightNeighbor_eq_none (by change n ≤ n - 1 + 1; omega)
  rcases h with h | h
  · rw [hl] at h
    cases h
  · rw [hr] at h
    cases h

end ConsecutiveMarkBlock

variable {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

local notation "h₁" => Nat.le_trans (show (1 : ℕ) ≤ 2 from by decide) hn
local notation "R" => harmonicAffineEndRadii d hn
local notation "xFin" => finiteCoordinate d
local notation "W" => outputHalfPlaneCoordinate d

/-- Each full harmonic input cap is contained in the corresponding singleton plateau. -/
theorem blockMask_one_on_harmonicInput (i : Fin n) {z : ℂ} (hz : z ∈ d.surface)
    (hCap : ‖W z - (xFin i : ℂ)‖ ≤ (R).input i) :
    blockMask xFin (ConsecutiveMarkBlock.singleton i) (W z) = 1 := by
  let B := ConsecutiveMarkBlock.singleton i
  have hRad : 0 < B.radius xFin (W z) :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d hz i))
  apply blockMask_one (coordinate_strictMono d) hRad
  · change xFin i - xFin i ≤ (8 / 15 : ℝ) * B.radius xFin (W z)
    rw [sub_self]
    positivity
  · intro j hj
    have hNe : i ≠ j := (B.neighbor_ne_first hj).symm
    have hGap := harmonicAffineEndRadii_input_le_gap d hn hNe
    rw [← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at hGap
    change B.radius xFin (W z) ≤ (4 / 9 : ℝ) * |xFin j - xFin i|
    have hB : B.radius xFin (W z) ≤ (R).input i := hCap
    linarith [abs_nonneg (xFin j - xFin i)]

/-- The entire harmonic output exterior has unit weight on the complete block. -/
theorem blockMask_one_on_harmonicOutput {z : ℂ} (hz : z ∈ d.surface)
    (hExt : (R).output ≤ ‖W z - (affineOutputAnchor d h₁ : ℂ)‖) :
    blockMask xFin (ConsecutiveMarkBlock.entire h₁) (W z) = 1 := by
  let B := ConsecutiveMarkBlock.entire h₁
  have hRad : 0 < B.radius xFin (W z) :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d hz B.first))
  apply blockMask_one (coordinate_strictMono d) hRad
  · have hW : B.width xFin = inputWidth d h₁ := rfl
    have hB : (R).output ≤ B.radius xFin (W z) := hExt
    rw [harmonicAffineEndRadii_output,← hW] at hB
    linarith
  · intro j hj
    exact (ConsecutiveMarkBlock.entire_no_neighbors h₁ hj).elim

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The actual global block Hamiltonian supplies the stable harmonic profiles
when the geometric support separation has been established. -/
theorem blockHamiltonianForm_harmonicPlateaus (P : O → O → StripData form)
    (X : Fin (n + 1) → O) (F : PolygonData d form)
    (hF : ∀ z ∈ d.surface, ∀ x, F.hamiltonianForm z x = blockHamiltonianForm P X d z x)
    (hSeparate : ∀ z ∈ d.surface, ∀ B C : ConsecutiveMarkBlock n,
      C ≠ B → blockMask xFin B (W z) ≠ 0 → blockMask xFin C (W z) = 0) :
    (R).HamiltonianPlateaus F (pathStripData P X) where
  input i {z} hz hCap x := by
    let B := ConsecutiveMarkBlock.singleton i
    have hB : blockMask xFin B (W z) = 1 := blockMask_one_on_harmonicInput d hn i hz hCap
    have h0 : blockMask xFin B (W z) ≠ 0 := by rw [hB]; exact one_ne_zero
    have h := blockHamiltonianForm_eq_neck P X d B z x hB (fun C hC ↦ hSeparate z hz B C hC h0)
    rw [hF z hz x,h]
    simp only [B,blockPairData,pathStripData,Fin.cases_succ,
      ConsecutiveMarkBlock.singleton_first,ConsecutiveMarkBlock.singleton_last]
  output {z} hz hExt x := by
    let B := ConsecutiveMarkBlock.entire h₁
    have hB : blockMask xFin B (W z) = 1 := blockMask_one_on_harmonicOutput d hn hz hExt
    have h0 : blockMask xFin B (W z) ≠ 0 := by rw [hB]; exact one_ne_zero
    have h := blockHamiltonianForm_eq_neck P X d B z x hB (fun C hC ↦ hSeparate z hz B C hC h0)
    rw [hF z hz x,h]
    simp only [B,blockPairData,pathStripData,Fin.cases_zero,ConsecutiveMarkBlock.entire_first_castSucc,
      ConsecutiveMarkBlock.entire_last_succ]
    rw [ConsecutiveMarkBlock.entire_first]

end JainFirst.NativeInterface.V2
