module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingClock
public import JainFirst.Unconditional.ContinuationData.PerturbationCore
public import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.Ring
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Round trips through the same two selected moving continuation members

The supplied families and parameters are retained. The whole almost complex
structure is the original autonomous structure. The Hamiltonian is assembled
from the two actual permitted perturbations, with their original sign. At
neck zero this is literally the original autonomous datum. At every neck at
least one, both separated transition windows are exactly the originally
selected members. This construction selects no regular parameter and proves
no compactness or gluing statement about solutions.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => JainFirst.Analysis.HilbertParameters

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Translate the original scalar Hamiltonian in the longitudinal variable,
leaving its target and transverse-time arguments unchanged. -/
def shiftHamiltonian (P : ContinuationHamiltonian I M) (r : ℝ) :
    ContinuationHamiltonian I M := by
  have hs : ContDiff ℝ ∞ (fun z : R2 ↦ (z.1 + r, z.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  exact ⟨fun q ↦ P ((q.1.1 + r, q.1.2), q.2),
    P.contMDiff.comp ((hs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩

omit [IsManifold I ∞ M] in
@[simp] theorem shiftHamiltonian_apply (P : ContinuationHamiltonian I M)
    (r s t : ℝ) (x : M) :
    shiftHamiltonian P r ((s, t), x) = P ((s + r, t), x) := rfl

/-- Two original parameter Hamiltonians on translated windows; the gate
makes the finite zero-neck face exactly autonomous. -/
def neckPerturbation (Pplus Pminus : ContinuationHamiltonian I M) (T : ℝ) :
    ContinuationHamiltonian I M :=
  ⟨fun q ↦ gate T * (shiftHamiltonian Pplus T q +
      shiftHamiltonian Pminus (-T) q),
    contMDiff_const.mul
      ((shiftHamiltonian Pplus T).contMDiff.add
        (shiftHamiltonian Pminus (-T)).contMDiff)⟩

omit [IsManifold I ∞ M] in
@[simp] theorem neckPerturbation_apply
    (Pplus Pminus : ContinuationHamiltonian I M) (T s t : ℝ) (x : M) :
    neckPerturbation Pplus Pminus T ((s, t), x) =
      gate T * (Pplus ((s + T, t), x) + Pminus ((s - T, t), x)) := by
  simp only [neckPerturbation, ContMDiffMap.coeFn_mk,
    shiftHamiltonian_apply, sub_eq_add_neg]

omit [IsManifold I ∞ M] in
/-- Joint smoothness includes the neck variable, before it is fixed. -/
theorem jointSmooth_neckPerturbation
    (Pplus Pminus : ContinuationHamiltonian I M) :
    ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ neckPerturbation Pplus Pminus q.1.1 (q.1.2, q.2)) := by
  have hT : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ q.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hs : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ q.1.2.1) :=
    (contDiff_fst.contMDiff.comp contMDiff_snd).comp contMDiff_fst
  have ht : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ q.1.2.2) :=
    (contDiff_snd.contMDiff.comp contMDiff_snd).comp contMDiff_fst
  have hp := Pplus.contMDiff.comp
    (((hs.add hT).prodMk_space ht).prodMk contMDiff_snd)
  have hm := Pminus.contMDiff.comp
    (((hs.add hT.neg).prodMk_space ht).prodMk contMDiff_snd)
  exact (contDiff_gate.contMDiff.comp hT).mul (hp.add hm)

variable {A : StripData form} {O K : Set M}

/-- Retain both supplied admissible families and both selected parameters;
the result is an actual continuation datum at every neck. -/
def data
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) (T : ℝ) : ContinuationData form :=
  (ContinuationData.ofStripData A).perturbHamiltonian
    (neckPerturbation (Kplus.perturbation bplus) (Kminus.perturbation bminus) T) 1

theorem data_sameComplexStructure
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) (T : ℝ) :
    (data Kplus Kminus bplus bminus T).complexStructure =
      (ContinuationData.ofStripData A).complexStructure := rfl

private theorem ofStripData_structure (A : StripData form) (s t : ℝ) (x : M) :
    (ContinuationData.ofStripData A).complexStructure.tangentEndomorphism ((s, t), x) =
      A.complexStructure.tangentEndomorphism (t, x) := by
  ext v
  simp only [ContinuationData.ofStripData,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp,
    ContMDiffAlmostComplexStructureFamily.ofContMDiff,
    ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

/-- Every neck keeps the exact autonomous endomorphism at every target point. -/
theorem data_structure
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) (T s t : ℝ) (x : M) :
    (data Kplus Kminus bplus bminus T).complexStructure.tangentEndomorphism ((s, t), x) =
      A.complexStructure.tangentEndomorphism (t, x) := by
  rw [data_sameComplexStructure]
  exact ofStripData_structure A s t x

theorem data_hamiltonian
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) (T s t : ℝ) (x : M) :
    (data Kplus Kminus bplus bminus T).hamiltonian ((s, t), x) =
      A.hamiltonian (t, x) -
        gate T * (Kplus.perturbation bplus ((s + T, t), x) +
          Kminus.perturbation bminus ((s - T, t), x)) := by
  simp only [data, ContinuationData.perturbHamiltonian_apply, one_smul,
    neckPerturbation_apply]
  rfl

theorem member_hamiltonian
    (F : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (b : Λ) (s t : ℝ) (x : M) :
    (F.data b).hamiltonian ((s, t), x) =
      A.hamiltonian (t, x) - F.perturbation b ((s, t), x) := by
  rw [F.data_def]
  simp only [ContinuationData.perturbHamiltonian_apply, one_smul]
  rfl

/-- The selected perturbation vanishes on the original negative collar. -/
theorem perturbation_zero_negative
    (F : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (b : Λ) {s : ℝ} (hs : s ≤ 0) (t : ℝ) (x : M) :
    F.perturbation b ((s, t), x) = 0 := by
  have h := (F.exact_negative b).hamiltonian s hs t x
  rw [member_hamiltonian] at h
  linarith

/-- The selected perturbation vanishes on the original positive collar. -/
theorem perturbation_zero_positive
    (F : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (b : Λ) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) (x : M) :
    F.perturbation b ((s, t), x) = 0 := by
  have h := (F.exact_positive b).hamiltonian s hs t x
  rw [member_hamiltonian] at h
  linarith

private theorem continuationData_eq_of_coefficients
    (D₁ D₂ : ContinuationData form)
    (hH : D₁.hamiltonian = D₂.hamiltonian)
    (hJ : D₁.complexStructure = D₂.complexStructure) : D₁ = D₂ := by
  cases D₁
  cases D₂
  cases hH
  cases hJ
  rfl

/-- Literal equality with identity data, including the whole structure. -/
theorem data_zero
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) :
    data Kplus Kminus bplus bminus 0 = ContinuationData.ofStripData A := by
  apply continuationData_eq_of_coefficients
  · ext q
    rcases q with ⟨⟨s, t⟩, x⟩
    rw [data_hamiltonian, gate_zero, zero_mul, sub_zero]
    rfl
  · rfl

/-- Exact selected entering member on the whole left region at every long neck. -/
theorem data_hamiltonian_left
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ T)
    (t : ℝ) (x : M) :
    (data Kplus Kminus bplus bminus T).hamiltonian ((s, t), x) =
      (Kplus.data bplus).hamiltonian ((s + T, t), x) := by
  rw [data_hamiltonian, member_hamiltonian, gate_eq_one hT, one_mul,
    perturbation_zero_negative Kminus bminus (by linarith), add_zero]

/-- Exact selected leaving member on the whole right region at every long neck. -/
theorem data_hamiltonian_right
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) {T s : ℝ} (hT : 1 ≤ T) (hs : 1 - T ≤ s)
    (t : ℝ) (x : M) :
    (data Kplus Kminus bplus bminus T).hamiltonian ((s, t), x) =
      (Kminus.data bminus).hamiltonian ((s - T, t), x) := by
  rw [data_hamiltonian, member_hamiltonian, gate_eq_one hT, one_mul,
    perturbation_zero_positive Kplus bplus (by linarith), zero_add]

/-- The structures of the assembled datum and any supplied family member are
identical at the same transverse time, at every longitudinal shift. -/
theorem data_structure_member
    (Kplus Kminus F : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus b : Λ) (T s r t : ℝ) (x : M) :
    (data Kplus Kminus bplus bminus T).complexStructure.tangentEndomorphism
        ((s, t), x) =
      (F.data b).complexStructure.tangentEndomorphism ((r, t), x) := by
  rw [data_sameComplexStructure, F.sameComplexStructure,
    ofStripData_structure, ofStripData_structure]

/-- The overlap of the two comparison collars is the original autonomous
datum, before any equation or solution has been considered. -/
theorem data_exact_middle
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) (T : ℝ) :
    (data Kplus Kminus bplus bminus T).ExactOnStripData A (Icc (1 - T) T) := by
  refine ⟨?_, ?_⟩
  · intro s hs t x
    rw [data_hamiltonian,
      perturbation_zero_positive Kplus bplus (by linarith [hs.1]),
      perturbation_zero_negative Kminus bminus (by linarith [hs.2]),
      add_zero, mul_zero, sub_zero]
  · intro s _ t x
    exact data_structure Kplus Kminus bplus bminus T s t x

/-- Both original autonomous tails are retained at every nonnegative neck. -/
theorem data_exact_tails
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) {T : ℝ} (hT : 0 ≤ T) :
    (data Kplus Kminus bplus bminus T).ExactOnStripData A
      (Iic (-T) ∪ Ici (T + 1)) := by
  refine ⟨?_, ?_⟩
  · intro s hs t x
    rw [data_hamiltonian]
    rcases hs with hs | hs
    · change s ≤ -T at hs
      rw [perturbation_zero_negative Kplus bplus (by linarith),
        perturbation_zero_negative Kminus bminus (by linarith),
        add_zero, mul_zero, sub_zero]
    · change T + 1 ≤ s at hs
      rw [perturbation_zero_positive Kplus bplus (by linarith),
        perturbation_zero_positive Kminus bminus (by linarith),
        add_zero, mul_zero, sub_zero]
  · intro s _ t x
    exact data_structure Kplus Kminus bplus bminus T s t x

/-- The real selected Hamiltonians, including their sign, are recovered by
the zero-Hamiltonian cylindrical specialization. -/
theorem data_hamiltonian_of_zero
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (T s t : ℝ) (x : M) :
    (data Kplus Kminus bplus bminus T).hamiltonian ((s, t), x) =
      gate T * ((Kplus.data bplus).hamiltonian ((s + T, t), x) +
        (Kminus.data bminus).hamiltonian ((s - T, t), x)) := by
  rw [data_hamiltonian, member_hamiltonian, member_hamiltonian, hZero]
  ring

/-- Joint smoothness of the actual selected Hamiltonian with respect to the
neck, both source coordinates, and the original target point. -/
theorem jointSmooth_data_hamiltonian
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) :
    ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦
        (data Kplus Kminus bplus bminus q.1.1).hamiltonian (q.1.2, q.2)) := by
  have hBase : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦
        (ContinuationData.ofStripData A).hamiltonian (q.1.2, q.2)) :=
    (ContinuationData.ofStripData A).hamiltonian.contMDiff.comp
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  simpa only [data, ContinuationData.perturbHamiltonian_apply, one_smul] using
    hBase.sub (jointSmooth_neckPerturbation
      (Kplus.perturbation bplus) (Kminus.perturbation bminus))

end JainFirst.Pairwise.NativeRelativeContinuationMoving
