module

public import JainFirst.PaperFaithful.Pearl2.CliffordIncidence
public import JainFirst.Floer.V5.Cards.Morse3Pi
public import JainFirst.PaperFaithful.Pearl2.CliffordCircle
import all JainFirst.Floer.V5.Cards.Morse3Pi
import all JainFirst.Floer.V5.Cards.Morse3Models
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# All actual Clifford product-height critical points and their integer indices

The actual canonical finite-product atlas is the same one used by
`CliffordMorseProducts`. The critical points are exactly the tuples of north and
south height poles. Their full integer Morse index is the number of north-pole
coordinates. The finite-subset generator correspondence below is constructed from
those actual critical points and preserves their integer degrees.

Only unconditional generic Morse geometry is reused from the `V5/Morse3*` files.
There is no V5 Floer or count premise.
-/

public noncomputable section

open Function Metric Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev CircleModel := EuclideanSpace ℝ (Fin 1)

attribute [local instance] cliffordCircleFinrankFact cliffordCircleCharts
  cliffordCircleManifold

/-- CE04, construction-existence; AD08, adaptation. The actual canonical smooth
finite product of circles, retaining the original product atlas. -/
abbrev CliffordMorseSpace (n : ℕ) := PiSpace CircleModel Circle (Fin n)

local instance (n : ℕ) : CompactSpace (CliffordMorseSpace n) :=
  (BoundarylessModel.homeomorph (piModel CircleModel (Fin n)) (Fin n → Circle)).compactSpace

local instance (n : ℕ) : T2Space (CliffordMorseSpace n) :=
  (BoundarylessModel.homeomorph (piModel CircleModel (Fin n)) (Fin n → Circle)).t2Space

/-- AD08, adaptation. The actual sum of the specified circle height function. -/
def cliffordProductHeight (maximum : Circle) (n : ℕ) : CliffordMorseSpace n → ℝ :=
  piFunction (ι := Fin n) (E := CircleModel) (sphereHeight maximum)

/-- AD08, adaptation. The actual product height is Morse on the fixed canonical atlas. -/
theorem isMorse_cliffordProductHeight (maximum : Circle) (n : ℕ) :
    IsMorse 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) := by
  let hf := isMorse_sphereHeight (n := 1) maximum
  obtain ⟨A, hA⟩ := hf.exists_isAdaptedPseudoGradient
  obtain ⟨Y, hfY, _, _, _⟩ := exists_pi_morseSmale_unique_index_zero
    (ι := Fin n) hf hA hA.isMorseSmale_sphereHeight
    (sphereHeight_unique_index_zero (by decide : (1 : ℕ) ≠ 0) maximum)
  exact hfY

attribute [local instance low] chartedSpaceProd
attribute [local instance] isManifold_chartedSpaceProd

/-- AD08, adaptation. All actual critical points of the product height are exactly
the tuples whose coordinates are its two specified height poles. -/
theorem mem_criticalPoints_cliffordProductHeight_iff (maximum : Circle) (n : ℕ)
    (p : CliffordMorseSpace n) :
    p ∈ criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) ↔
      ∀ j, (p : Fin n → Circle) j = maximum ∨ (p : Fin n → Circle) j = -maximum := by
  induction n with
  | zero =>
    constructor
    · intro _ j
      exact j.elim0
    · intro _
      rw [mem_criticalPoints_iff_mfderiv_eq_zero]
      exact Subsingleton.elim _ _
  | succ n ih =>
    let e := splitPi (E := CircleModel) (M := Circle) n
    change p ∈ criticalPoints _
      (piFunction (ι := Fin (n + 1)) (E := CircleModel) (sphereHeight maximum)) ↔ _
    rw [← splitPi_function (sphereHeight maximum) n]
    rw [(e.isLocalDiffeomorph p).mem_criticalPoints_comp_iff (by simp)]
    rw [mem_criticalPoints_comp_fst_add_comp_snd_iff_chartedSpaceProd
      ((isMorse_cliffordProductHeight maximum n).contMDiff.mdifferentiable (by simp) _)
      ((isMorse_sphereHeight (n := 1) maximum).contMDiff.mdifferentiable (by simp) _)]
    rw [ih, mem_criticalPoints_iff_mfderiv_eq_zero, mfderiv_sphereHeight_eq_zero_iff]
    constructor
    · rintro ⟨hinit, hlast⟩ j
      exact Fin.lastCases hlast (fun k ↦ hinit k) j
    · intro h
      exact ⟨fun j ↦ h j.castSucc, h (Fin.last n)⟩

private def poleTuple (maximum : Circle) {n : ℕ} (b : Fin n → Bool) :
    CliffordMorseSpace n :=
  BoundarylessModel.homeomorph (piModel CircleModel (Fin n)) (Fin n → Circle)
    (fun j ↦ if b j then maximum else -maximum)

private theorem poleTuple_critical (maximum : Circle) {n : ℕ} (b : Fin n → Bool) :
    poleTuple maximum b ∈
      criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) := by
  rw [mem_criticalPoints_cliffordProductHeight_iff]
  intro j
  change (if b j then maximum else -maximum) = maximum ∨
    (if b j then maximum else -maximum) = -maximum
  cases b j <;> simp

private theorem poleTuple_index (maximum : Circle) {n : ℕ} (b : Fin n → Bool) :
    manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n)
      (poleTuple maximum b) = ∑ j, if b j then 1 else 0 := by
  induction n with
  | zero =>
    have h := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, Fin 0 → CircleModel))
      (f := cliffordProductHeight maximum 0) (x := poleTuple maximum b)
    have hd : Module.finrank ℝ (Fin 0 → CircleModel) = 0 :=
      Module.finrank_zero_iff.mpr inferInstance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ n ih =>
    let e := splitPi (E := CircleModel) (M := Circle) n
    let bn : Fin n → Bool := fun j ↦ b j.castSucc
    let p := poleTuple maximum b
    let hfN := isMorse_cliffordProductHeight maximum n
    let hfC := isMorse_sphereHeight (n := 1) maximum
    let hfP := hfN.comp_fst_add_comp_snd_chartedSpaceProd hfC
    have hcN := poleTuple_critical maximum bn
    have hcC : (e p).2 ∈ criticalPoints (𝓡 1) (sphereHeight maximum) := by
      rw [mem_criticalPoints_iff_mfderiv_eq_zero, mfderiv_sphereHeight_eq_zero_iff]
      change (if b (Fin.last n) then maximum else -maximum) = maximum ∨
        (if b (Fin.last n) then maximum else -maximum) = -maximum
      cases b (Fin.last n) <;> simp
    have hcP : e p ∈ criticalPoints 𝓘(ℝ, (Fin n → CircleModel) × CircleModel)
        (cliffordProductHeight maximum n ∘ Prod.fst + sphereHeight maximum ∘ Prod.snd) := by
      rw [mem_criticalPoints_comp_fst_add_comp_snd_iff_chartedSpaceProd
        (hfN.contMDiff.mdifferentiable (by simp) _) (hfC.contMDiff.mdifferentiable (by simp) _)]
      exact ⟨hcN, hcC⟩
    change manifoldMorseIndex _
      (piFunction (ι := Fin (n + 1)) (E := CircleModel) (sphereHeight maximum)) p = _
    rw [← splitPi_function (sphereHeight maximum) n,
      index_comp_models e (hfP.contMDiff.of_le (by simp) _)
        (mem_criticalPoints_iff_mfderiv_eq_zero.mp hcP),
      manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd
        (hfN.contMDiff.of_le (by simp) _) (hfC.contMDiff.of_le (by simp) _)]
    change manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n)
        (poleTuple maximum bn) + manifoldMorseIndex (𝓡 1) (sphereHeight maximum)
          (if b (Fin.last n) then maximum else -maximum) = _
    rw [ih, Fin.sum_univ_castSucc]
    cases b (Fin.last n) <;> simp [bn]

/-- CE04, construction-existence; AD08, adaptation. The actual critical point
specified by its finite subset of maximum coordinates on the same product atlas. -/
def cliffordMorsePoint (maximum : Circle) {n : ℕ} (S : Finset (Fin n)) :
    CliffordMorseSpace n :=
  BoundarylessModel.homeomorph (piModel CircleModel (Fin n)) (Fin n → Circle)
    (cliffordCriticalPoint maximum (-maximum) S)

/-- AD08, adaptation. Each specified pole tuple is an actual critical point. -/
theorem cliffordMorsePoint_critical (maximum : Circle) {n : ℕ} (S : Finset (Fin n)) :
    cliffordMorsePoint maximum S ∈
      criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) := by
  classical
  simpa [poleTuple, cliffordMorsePoint, cliffordCriticalPoint] using
    poleTuple_critical maximum (fun j ↦ decide (j ∈ S))

/-- AD08, adaptation. The actual full integer Morse index is exactly the cardinality
used in the Clifford unary dimension equation. -/
theorem cliffordMorsePoint_index (maximum : Circle) {n : ℕ} (S : Finset (Fin n)) :
    manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n)
      (cliffordMorsePoint maximum S) = S.card := by
  classical
  have h := poleTuple_index maximum (fun j ↦ decide (j ∈ S))
  simpa [poleTuple, cliffordMorsePoint, cliffordCriticalPoint] using h

/-- AD08, adaptation. All actual product-height critical points are exhausted by
the finite-subset generators. The correspondence uses their actual coordinates. -/
def cliffordMorseGeneratorEquiv (maximum : Circle) (n : ℕ) :
    criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) ≃
      Finset (Fin n) := by
  classical
  refine
    { toFun := fun p ↦ Finset.univ.filter (fun j ↦ (p.val : Fin n → Circle) j = maximum)
      invFun := fun S ↦ ⟨cliffordMorsePoint maximum S, cliffordMorsePoint_critical maximum S⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    apply Subtype.ext
    apply (BoundarylessModel.homeomorph (piModel CircleModel (Fin n))
      (Fin n → Circle)).symm.injective
    funext j
    rcases (mem_criticalPoints_cliffordProductHeight_iff maximum n p.val).mp p.property j with h | h
    · simp [cliffordMorsePoint, cliffordCriticalPoint, h]
    · have hne := ne_neg_of_mem_unit_sphere ℝ maximum
      simp [cliffordMorsePoint, cliffordCriticalPoint, h, hne.symm]
  · intro S
    ext j
    have hne := ne_neg_of_mem_unit_sphere ℝ maximum
    by_cases hj : j ∈ S <;> simp [cliffordMorsePoint, cliffordCriticalPoint, hj, hne.symm]

/-- AD08, adaptation. The exhaustive actual generator correspondence preserves the
full integer Morse grading used in the class-refined pearl calculation. -/
theorem cliffordMorseGeneratorEquiv_index (maximum : Circle) (n : ℕ)
    (p : criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n)) :
    manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) p.val =
      (cliffordMorseGeneratorEquiv maximum n p).card := by
  have h := cliffordMorsePoint_index maximum (cliffordMorseGeneratorEquiv maximum n p)
  have hp := congrArg Subtype.val ((cliffordMorseGeneratorEquiv maximum n).symm_apply_apply p)
  change cliffordMorsePoint maximum (cliffordMorseGeneratorEquiv maximum n p) = p.val at hp
  rwa [hp] at h

/-- CE04, construction-existence; AD08, adaptation. A finite enumeration of all
actual critical generators, induced by the proved subset correspondence. -/
def cliffordMorseGeneratorsFintype (maximum : Circle) (n : ℕ) :
    Fintype (criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n)) :=
  Fintype.ofEquiv (Finset (Fin n)) (cliffordMorseGeneratorEquiv maximum n).symm

/-- AD08, adaptation. There are exactly two choices of pole in each actual Morse
coordinate, including exactly one generator in the empty product. -/
theorem cliffordMorseGenerators_card (maximum : Circle) (n : ℕ) :
    Nat.card (criticalPoints 𝓘(ℝ, Fin n → CircleModel)
      (cliffordProductHeight maximum n)) = 2 ^ n := by
  rw [Nat.card_congr (cliffordMorseGeneratorEquiv maximum n)]
  simp [Nat.card_eq_fintype_card, Fintype.card_finset]

end JainFirst.PaperFaithful.Pearl2
