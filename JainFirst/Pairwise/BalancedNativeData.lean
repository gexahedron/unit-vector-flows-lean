module

public import JainFirst.Floer.StripCore
public import JainFirst.Pairwise.BalancedGradientArcs
public import TauCeti.Geometry.Symplectic.StandardCompatible

@[expose] public section

/-!
# The balanced equation in the actual native strip convention

The manuscript uses `ι_X ω = -dH`, whereas Tau Ceti uses `ι_X ω = dH`.
Consequently the native Hamiltonian for the manuscript's `ε cos q cos p` is
`-ε cos q cos p`.  The theorem below proves the vector field and native
Cauchy--Riemann identity, rather than identifying sign conventions implicitly.
-/

noncomputable section

open Set TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Simplification15.BalancedNative

open Floer Simplification14

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Plane := ℝ × ℝ
abbrev PlaneModel := 𝓘(ℝ, Plane)

/-- The standard smooth form `dq ∧ dp` on the real coordinate cover. -/
def planeForm : SmoothTwoForm PlaneModel Plane :=
  (stdSymplecticForm (V := ℝ)).constSmooth

@[simp] theorem planeForm_apply (x v w : Plane) :
    planeForm.eval₂ x v w = v.1 * w.2 - v.2 * w.1 := by
  rw [planeForm, SymplecticForm.constSmooth_apply, stdSymplecticForm_apply]
  simp [mul_comm]

/-- Explicit adapter from the manuscript's minus-contraction convention to
Tau Ceti's plus-contraction convention. -/
def nativeBalancedHamiltonian (ε : ℝ) (x : Plane) : ℝ :=
  -ε * Real.cos x.1 * Real.cos x.2

/-- Native Hamiltonian vector field, with the sign adapter evaluated. -/
theorem nativeBalancedVectorField (ε : ℝ) (x : Plane) :
    planeForm.hamiltonianVectorField (nativeBalancedHamiltonian ε) x =
      (ε * Real.cos x.1 * Real.sin x.2,
       -ε * Real.sin x.1 * Real.cos x.2) := by
  rw [planeForm, SymplecticForm.hamiltonianVectorField_constSmooth]
  symm
  apply ((stdSymplecticForm (V := ℝ)).eq_hamiltonianVectorField_iff
    (nativeBalancedHamiltonian ε) x _).mpr
  intro v
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).cos.const_mul (-ε)).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).cos)
  change HasFDerivAt (nativeBalancedHamiltonian ε) _ x at h
  rw [h.fderiv]
  simp [stdSymplecticForm_apply]
  ring

/-- The constant standard complex structure, as a native smooth family. -/
def planeComplexFamily :
    ContMDiffAlmostComplexStructureFamily PlaneModel Plane (𝓘(ℝ)) ℝ ⊤ :=
  ContMDiffAlmostComplexStructureFamily.const
    ((AlmostComplexStructure.product ℝ).constSmooth.toContMDiff ⊤)

@[simp] theorem planeComplexFamily_apply (t : ℝ) (x v : Plane) :
    planeComplexFamily.tangentEndomorphism (t, x) v = (-v.2, v.1) := by
  rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
    planeComplexFamily, ContMDiffAlmostComplexStructureFamily.freeze_const,
    SmoothAlmostComplexStructure.toContMDiff_apply,
    AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply]

/-- Actual native Floer data of the balanced coordinate model. -/
def stripData (ε : ℝ) : StripData planeForm where
  hamiltonian := ⟨fun z ↦ nativeBalancedHamiltonian ε z.2, by
    have h : ContDiff ℝ ∞ (nativeBalancedHamiltonian ε) := by
      unfold nativeBalancedHamiltonian
      fun_prop
    exact h.contMDiff.comp contMDiff_snd⟩
  complexStructure := planeComplexFamily
  tame := by
    intro t x v hv
    rw [planeComplexFamily_apply, planeForm_apply]
    have h : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra! h
      apply hv
      exact Prod.ext h.1 h.2
    rcases h with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
    · nlinarith [sq_nonneg v.1, sq_pos_of_ne_zero h]
  invariant := by
    intro t x v w
    rw [planeComplexFamily_apply, planeComplexFamily_apply,
      planeForm_apply, planeForm_apply]
    ring

@[simp] theorem stripData_hamiltonian (ε t : ℝ) (x : Plane) :
    (stripData ε).hamiltonian (t, x) = nativeBalancedHamiltonian ε x := rfl

@[simp] theorem stripData_complexStructure (ε : ℝ) :
    (stripData ε).complexStructure = planeComplexFamily := rfl

/-- Applied manifold derivatives in this model are the actual Fréchet derivatives.
The explicit application avoids changing tangent-bundle instances implicitly. -/
theorem nativePlaneDerivative_eq (u : Plane → Plane) (z v : Plane) :
    mfderiv PlaneModel PlaneModel u z v = fderiv ℝ u z v := by
  rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]

/-- For every actual square map, the native CR expression is exactly the
balanced residual previously calculated from ordinary derivatives. -/
theorem nativeStripResidual_eq (ε : ℝ)
    (u : C(ChordInterval × ChordInterval, Plane)) (z : Plane) :
    mfderiv PlaneModel PlaneModel (stripMap u) z (1, 0) +
      (stripData ε).complexStructure.tangentEndomorphism (z.2, stripMap u z)
        (stripTimeDerivative (stripData ε) u z) =
      balancedStripResidual ε (stripMap u) z := by
  rw [stripData_complexStructure, planeComplexFamily_apply]
  simp only [stripTimeDerivative, stripData_hamiltonian, nativeBalancedVectorField,
    nativePlaneDerivative_eq]
  unfold balancedStripResidual planeComplexStructure balancedForce
  let a : Plane := fderiv ℝ (stripMap u) z (1, 0)
  let b : Plane := fderiv ℝ (stripMap u) z (0, 1)
  let c : ℝ := -ε * Real.sin (stripMap u z).1 * Real.cos (stripMap u z).2
  let d : ℝ := ε * Real.cos (stripMap u z).1 * Real.sin (stripMap u z).2
  change (a + (-(b.2 - c), b.1 - d) : Plane) =
    a + (-b.2, b.1) + (c, -ε * Real.cos (stripMap u z).1 * Real.sin (stripMap u z).2)
  apply Prod.ext <;> dsimp [a, b, c, d] <;> ring

/-- The real axis gives the actual lower and upper boundary conditions in
this coordinate cover. -/
def realAxis : Set Plane := {x | x.2 = 0}

/-- Every critical real point yields a native constant Hamiltonian chord. -/
def realChord (ε q : ℝ) (hq : Real.sin q = 0) :
    HamiltonianChord (stripData ε) realAxis realAxis :=
  ⟨ContinuousMap.const _ (q, 0), by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · exact contMDiff_const.contMDiffOn
    · intro t _
      change mfderiv 𝓘(ℝ) PlaneModel (fun _ : ℝ ↦ (q, (0 : ℝ))) t (1 : ℝ) = _
      rw [mfderiv_const]
      simp [nativeBalancedVectorField, hq]
      rfl⟩

@[simp] theorem realChord_apply (ε q : ℝ) (hq : Real.sin q = 0)
    (t : ChordInterval) : (realChord ε q hq).val t = (q, 0) := rfl

end JainFirst.Simplification15.BalancedNative
