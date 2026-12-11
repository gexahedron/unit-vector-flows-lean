module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingData
public import JainFirst.Pairwise.NativeRelativeContinuationPerturbation
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Relative parameters on both selected moving comparison supports

The two original selected Hilbert parameters are translated by independent
relative directions. The added directions decay at the broken face and
vanish at neck zero. Their source supports move with the two actual
comparisons. This permits a free-region argument on the union of both
translated cores. The central-only exact-window family remains a separate
auxiliary construction.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

/-- Both original source cores, translated to the two moving comparison
windows. This is open even when the windows overlap at a short neck. -/
def translatedSourceCore (T : ℝ) : Set ℂ :=
  (fun z : ℂ ↦ z + (T : ℂ)) ⁻¹' sourceCore ∪
    (fun z : ℂ ↦ z - (T : ℂ)) ⁻¹' sourceCore

theorem isOpen_translatedSourceCore (T : ℝ) : IsOpen (translatedSourceCore T) :=
  (isOpen_sourceCore.preimage (continuous_id.add continuous_const)).union
    (isOpen_sourceCore.preimage (continuous_id.sub continuous_const))

theorem translatedSourceCore_nonempty (T : ℝ) : (translatedSourceCore T).Nonempty := by
  refine ⟨(⟨1 / 2 - T, 1 / 2⟩ : ℂ), Or.inl ?_⟩
  change (((⟨1 / 2 - T, 1 / 2⟩ : ℂ) + (T : ℂ)).re ∈
      Ioo (1 / 4 : ℝ) (3 / 4)) ∧
    (((⟨1 / 2 - T, 1 / 2⟩ : ℂ) + (T : ℂ)).im ∈
      Ioo (1 / 4 : ℝ) (3 / 4))
  norm_num

/-- The selected parameter is never reselected: the relative variation is
an explicitly vanishing affine translate in its original Hilbert space. -/
def shiftedParameter (b : Λ) (T : ℝ) (c : Λ) : Λ :=
  b + relativeScale T • c

@[simp] theorem shiftedParameter_zero (b : Λ) (T : ℝ) :
    shiftedParameter b T 0 = b := by simp [shiftedParameter]

@[simp] theorem shiftedParameter_zero_neck (b c : Λ) :
    shiftedParameter b 0 c = b := by simp [shiftedParameter]

theorem shiftedParameter_tendsto (b c : Λ) :
    Tendsto (fun T : ℝ ↦ shiftedParameter b T c) atTop (𝓝 b) := by
  simpa only [shiftedParameter, add_zero] using
    (tendsto_const_nhds (x := b)).add (tendsto_relativeScale_smul_zero c)

theorem shiftedParameter_surjective (b : Λ) {T : ℝ} (hT : 0 < T) :
    Function.Surjective (shiftedParameter b T) := by
  intro d
  obtain ⟨c, hc⟩ := relativeScale_smul_surjective (X := Λ) hT (d - b)
  refine ⟨c, ?_⟩
  simp only [shiftedParameter, hc]
  abel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

/-- The relative homotopy in the actual two translated comparison supports. -/
def translatedData (T : ℝ) (c : Λ × Λ) : ContinuationData form :=
  data Kplus Kminus (shiftedParameter bplus T c.1)
    (shiftedParameter bminus T c.2) T

/-- The relative direction Hamiltonian is the sum of the two original
shifted directions, with the original smooth neck gate. -/
def translatedPerturbation (T : ℝ) (c : Λ × Λ) : ContinuationHamiltonian I M :=
  neckPerturbation (Kplus.perturbation c.1) (Kminus.perturbation c.2) T

theorem translatedData_parameter_zero (T : ℝ) :
    translatedData Kplus Kminus bplus bminus T 0 =
      data Kplus Kminus bplus bminus T := by
  simp only [translatedData, Prod.fst_zero, Prod.snd_zero, shiftedParameter_zero]

theorem translatedData_zero (c : Λ × Λ) :
    translatedData Kplus Kminus bplus bminus 0 c = ContinuationData.ofStripData A := by
  unfold translatedData
  exact data_zero Kplus Kminus _ _

theorem translatedData_sameComplexStructure (T : ℝ) (c : Λ × Λ) :
    (translatedData Kplus Kminus bplus bminus T c).complexStructure =
      (ContinuationData.ofStripData A).complexStructure := rfl

theorem translatedData_exact_tails {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ) :
    (translatedData Kplus Kminus bplus bminus T c).ExactOnStripData A
      (Iic (-T) ∪ Ici (T + 1)) :=
  data_exact_tails Kplus Kminus _ _ hT

theorem translatedData_exact_middle (T : ℝ) (c : Λ × Λ) :
    (translatedData Kplus Kminus bplus bminus T c).ExactOnStripData A
      (Icc (1 - T) T) :=
  data_exact_middle Kplus Kminus _ _ T

/-- Exact affine relative perturbation of the same selected baseline. -/
theorem translatedData_eq_perturbHamiltonian (T : ℝ) (c : Λ × Λ) :
    translatedData Kplus Kminus bplus bminus T c =
      (data Kplus Kminus bplus bminus T).perturbHamiltonian
        (translatedPerturbation Kplus Kminus T c) (relativeScale T) := by
  apply NativeRelativeContinuation.continuationData_eq_of_coefficients
  · ext q
    rcases q with ⟨⟨s, t⟩, x⟩
    simp only [translatedData, data_hamiltonian, shiftedParameter,
      Kplus.perturbation_add, Kminus.perturbation_add,
      Kplus.perturbation_smul, Kminus.perturbation_smul,
      ContinuationData.perturbHamiltonian_apply, smul_eq_mul,
      translatedPerturbation, neckPerturbation_apply]
    ring
  · rfl

/-- The native residual varies in the two actual shifted Hamiltonian
directions, with no change to the candidate solution. -/
theorem translatedData_residual (T : ℝ) (c : Λ × Λ)
    (u : C(ChordInterval × ChordInterval, M)) (z : R2) :
    continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) u z =
      continuationNativeResidual (data Kplus Kminus bplus bminus T) u z +
        relativeScale T • continuationHamiltonianDirection
          (data Kplus Kminus bplus bminus T) u
          (translatedPerturbation Kplus Kminus T c) z := by
  rw [translatedData_eq_perturbHamiltonian]
  exact continuationNativeResidual_perturbHamiltonian _ u _ z _

/-- Joint smoothness in neck, both relative Hilbert parameters, source and
target follows from the actual original jointly smooth families. -/
theorem translatedData_jointSmooth_hamiltonian :
    ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦
        (translatedData Kplus Kminus bplus bminus q.1.1.1 q.1.1.2).hamiltonian
          (q.1.2, q.2)) := by
  have hparam : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I)
      𝓘(ℝ, ℝ × (Λ × Λ)) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦ q.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hc : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) 𝓘(ℝ, Λ × Λ) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦ q.1.1.2) :=
    contDiff_snd.contMDiff.comp hparam
  have hsource : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) S ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦ q.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hT : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦ q.1.1.1) :=
    contDiff_fst.contMDiff.comp hparam
  have hs : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦ q.1.2.1) :=
    contDiff_fst.contMDiff.comp hsource
  have ht : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦ q.1.2.2) :=
    contDiff_snd.contMDiff.comp hsource
  have ha := contDiff_relativeScale.contMDiff.comp hT
  have hp : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) 𝓘(ℝ, Λ) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦
        shiftedParameter bplus q.1.1.1 q.1.1.2.1) :=
    contMDiff_const.add (ha.smul (contDiff_fst.contMDiff.comp hc))
  have hm : ContMDiff ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) 𝓘(ℝ, Λ) ∞
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦
        shiftedParameter bminus q.1.1.1 q.1.1.2.2) :=
    contMDiff_const.add (ha.smul (contDiff_snd.contMDiff.comp hc))
  have hP := Kplus.jointSmooth_perturbation.comp
    ((hp.prodMk ((hs.add hT).prodMk_space ht)).prodMk contMDiff_snd)
  have hM := Kminus.jointSmooth_perturbation.comp
    ((hm.prodMk ((hs.sub hT).prodMk_space ht)).prodMk contMDiff_snd)
  have hbase := A.hamiltonian.contMDiff.comp (ht.prodMk contMDiff_snd)
  have hgate := contDiff_gate.contMDiff.comp hT
  have heq :
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦
        (translatedData Kplus Kminus bplus bminus q.1.1.1 q.1.1.2).hamiltonian
          (q.1.2, q.2)) =
      (fun q : ((ℝ × (Λ × Λ)) × R2) × M ↦
        A.hamiltonian (q.1.2.2, q.2) - gate q.1.1.1 *
          (Kplus.perturbation (shiftedParameter bplus q.1.1.1 q.1.1.2.1)
              ((q.1.2.1 + q.1.1.1, q.1.2.2), q.2) +
            Kminus.perturbation (shiftedParameter bminus q.1.1.1 q.1.1.2.2)
              ((q.1.2.1 - q.1.1.1, q.1.2.2), q.2))) := by
    funext q
    rcases q with ⟨⟨⟨T, c⟩, ⟨s, t⟩⟩, x⟩
    exact data_hamiltonian Kplus Kminus
      (shiftedParameter bplus T c.1) (shiftedParameter bminus T c.2) T s t x
  rw [heq]
  simpa only [Function.comp_apply, Pi.mul_apply, Pi.add_apply] using
    hbase.sub (hgate.mul (hP.add hM))

/-- The exact left-window error is a decaying original direction. -/
theorem translatedData_left_error (c : Λ × Λ) {T r : ℝ}
    (hT : 1 ≤ T) (hr : r ≤ 2 * T) (t : ℝ) (x : M) :
    (translatedData Kplus Kminus bplus bminus T c).hamiltonian ((r - T, t), x) -
        (Kplus.data bplus).hamiltonian ((r, t), x) =
      -(relativeScale T * Kplus.perturbation c.1 ((r, t), x)) := by
  have heq := data_hamiltonian_left Kplus Kminus
    (shiftedParameter bplus T c.1) (shiftedParameter bminus T c.2)
    hT (s := r - T) (by linarith) t x
  rw [sub_add_cancel] at heq
  rw [translatedData, heq, member_hamiltonian, member_hamiltonian]
  simp only [shiftedParameter, Kplus.perturbation_add, Kplus.perturbation_smul]
  ring

/-- The exact right-window error is a decaying original direction. -/
theorem translatedData_right_error (c : Λ × Λ) {T r : ℝ}
    (hT : 1 ≤ T) (hr : 1 ≤ r + 2 * T) (t : ℝ) (x : M) :
    (translatedData Kplus Kminus bplus bminus T c).hamiltonian ((r + T, t), x) -
        (Kminus.data bminus).hamiltonian ((r, t), x) =
      -(relativeScale T * Kminus.perturbation c.2 ((r, t), x)) := by
  have heq := data_hamiltonian_right Kplus Kminus
    (shiftedParameter bplus T c.1) (shiftedParameter bminus T c.2)
    hT (s := r + T) (by linarith) t x
  rw [add_sub_cancel_right] at heq
  rw [translatedData, heq, member_hamiltonian, member_hamiltonian]
  simp only [shiftedParameter, Kminus.perturbation_add, Kminus.perturbation_smul]
  ring

theorem translatedData_left_limit (c : Λ × Λ) (r t : ℝ) (x : M) :
    Tendsto (fun T : ℝ ↦
      (translatedData Kplus Kminus bplus bminus T c).hamiltonian ((r - T, t), x) -
        (Kplus.data bplus).hamiltonian ((r, t), x)) atTop (𝓝 0) := by
  have heq : (fun T : ℝ ↦
      (translatedData Kplus Kminus bplus bminus T c).hamiltonian ((r - T, t), x) -
        (Kplus.data bplus).hamiltonian ((r, t), x)) =ᶠ[atTop]
      fun T : ℝ ↦ -(relativeScale T * Kplus.perturbation c.1 ((r, t), x)) := by
    filter_upwards [eventually_ge_atTop (max 1 r)] with T hT
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hrT : r ≤ T := (le_max_right _ _).trans hT
    exact translatedData_left_error Kplus Kminus bplus bminus c hT1 (by linarith) t x
  exact ((by simpa only [zero_mul, neg_zero] using
    (tendsto_relativeScale_zero.mul_const (Kplus.perturbation c.1 ((r, t), x))).neg) :
      Tendsto (fun T : ℝ ↦ -(relativeScale T * Kplus.perturbation c.1 ((r, t), x)))
        atTop (𝓝 0)).congr' heq.symm

theorem translatedData_right_limit (c : Λ × Λ) (r t : ℝ) (x : M) :
    Tendsto (fun T : ℝ ↦
      (translatedData Kplus Kminus bplus bminus T c).hamiltonian ((r + T, t), x) -
        (Kminus.data bminus).hamiltonian ((r, t), x)) atTop (𝓝 0) := by
  have heq : (fun T : ℝ ↦
      (translatedData Kplus Kminus bplus bminus T c).hamiltonian ((r + T, t), x) -
        (Kminus.data bminus).hamiltonian ((r, t), x)) =ᶠ[atTop]
      fun T : ℝ ↦ -(relativeScale T * Kminus.perturbation c.2 ((r, t), x)) := by
    filter_upwards [eventually_ge_atTop (max 1 (1 - r))] with T hT
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hrT : 1 - r ≤ T := (le_max_right _ _).trans hT
    exact translatedData_right_error Kplus Kminus bplus bminus c hT1 (by linarith) t x
  exact ((by simpa only [zero_mul, neg_zero] using
    (tendsto_relativeScale_zero.mul_const (Kminus.perturbation c.2 ((r, t), x))).neg) :
      Tendsto (fun T : ℝ ↦ -(relativeScale T * Kminus.perturbation c.2 ((r, t), x)))
        atTop (𝓝 0)).congr' heq.symm

/-- If both original translated perturbation vector fields vanish, then the
actual assembled Hamiltonian vector field vanishes as well. -/
theorem data_zero_X_of_perturbations
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (T s t : ℝ) (x : M)
    (hp : form.hamiltonianVectorField
      (fun y ↦ Kplus.perturbation bplus ((s + T, t), y)) x = 0)
    (hm : form.hamiltonianVectorField
      (fun y ↦ Kminus.perturbation bminus ((s - T, t), y)) x = 0) :
    form.hamiltonianVectorField
      (fun y ↦ (data Kplus Kminus bplus bminus T).hamiltonian ((s, t), y)) x = 0 := by
  have hfun : (fun y ↦ (data Kplus Kminus bplus bminus T).hamiltonian ((s, t), y)) =
      (-gate T) •
        ((fun y ↦ Kplus.perturbation bplus ((s + T, t), y)) +
          (fun y ↦ Kminus.perturbation bminus ((s - T, t), y))) := by
    funext y
    rw [data_hamiltonian, hZero]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hpd : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ Kplus.perturbation bplus ((s + T, t), y)) x :=
    (((Kplus.perturbation bplus).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)).mdifferentiableAt
  have hmd : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ Kminus.perturbation bminus ((s - T, t), y)) x :=
    (((Kminus.perturbation bminus).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)).mdifferentiableAt
  rw [hfun, form.hamiltonianVectorField_const_smul,
    form.hamiltonianVectorField_add hpd hmd, hp, hm, add_zero, smul_zero]

end JainFirst.Pairwise.NativeRelativeContinuationMoving
