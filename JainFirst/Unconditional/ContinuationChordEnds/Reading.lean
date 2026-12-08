module

public import JainFirst.Unconditional.ContinuationChordEnds.Compactify
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
public import JainFirst.StripBubble2Native
public import JainFirst.Floer.StripDensityBeforeEnergy
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all JainFirst.StripBubble2Native
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore

/-!
# Pointwise readings of the limit equation on an exact endpoint collar

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

A limit level `v` is given in the intrinsic form delivered by the central equation passage: complex
linearity of the perturbed derivative for the continuation datum `K`. Where `K` agrees exactly with an
autonomous strip datum `A`, the equation and the density are literally those of `A`
(`equation_of_exactOnStripData`, `density_of_exactOnStripData`). Both only depend on the germ of the map
(`isComplexLinear_congr_of_eventuallyEq`, `floerEnergyDensity_congr_of_eventuallyEq`), so they pass to
localized squares. For a square, the intrinsic form is the native residual form
(`residual_eq_zero_iff_intrinsic`). For zero Hamiltonian, the density is the tame square of the time
derivative (`density_eq_tame_time_of_zeroH`).
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

/-- The intrinsic equation of a continuation datum at one point, as delivered by the central equation
passage. -/
def ContinuationEquationAt (K : ContinuationData form) (v : R2 → M) (z : R2) : Prop :=
  IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    ((K.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
    (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ K.hamiltonian (w, x)) v z).toLinearMap

/-- The intrinsic equation of an autonomous strip datum at one point. -/
def StripEquationAt (A : StripData form) (v : R2 → M) (z : R2) : Prop :=
  IsComplexLinearMap (AlmostComplexStructure.product ℝ) (A.domainStructure z (v z))
    (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ A.hamiltonian (w.2, x)) v z).toLinearMap

/-- The intrinsic continuation density of a raw map. -/
def continuationRawDensity (K : ContinuationData form) (v : R2 → M) (z : R2) : ℝ :=
  form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ K.hamiltonian (w, x)) v z

/-- The intrinsic strip density of a raw map. -/
def stripRawDensity (A : StripData form) (v : R2 → M) (z : R2) : ℝ :=
  form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ A.hamiltonian (w.2, x)) v z

theorem continuationStructure_apply (K : ContinuationData form) (z : R2) (x : M)
    (w : TangentSpace I x) :
    (K.complexStructure.freezeSmooth z).almostComplexStructureAt x w =
      K.complexStructure.tangentEndomorphism (z, x) w := by
  erw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  rfl

theorem domainStructure_apply' (A : StripData form) (z : R2) (x : M) (w : TangentSpace I x) :
    A.domainStructure z x w = A.complexStructure.tangentEndomorphism (z.2, x) w := by
  rw [StripData.domainStructure, ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freeze_apply]

/-- The continuation equation in native coordinates. -/
theorem continuationEquationAt_iff (K : ContinuationData form) (v : R2 → M) (z : R2) :
    ContinuationEquationAt K v z ↔
      mfderiv IR I v z (1, 0) + K.complexStructure.tangentEndomorphism (z, v z)
        (mfderiv IR I v z (0, 1) -
          form.hamiltonianVectorField (fun x ↦ K.hamiltonian (z, x)) (v z)) = 0 := by
  unfold ContinuationEquationAt
  rw [SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_iff, continuationStructure_apply]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- The endpoint equation in native coordinates. -/
theorem stripEquationAt_iff (A : StripData form) (v : R2 → M) (z : R2) :
    StripEquationAt A v z ↔
      mfderiv IR I v z (1, 0) + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv IR I v z (0, 1) -
          form.hamiltonianVectorField (fun x ↦ A.hamiltonian (z.2, x)) (v z)) = 0 := by
  unfold StripEquationAt
  rw [SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_iff, domainStructure_apply']
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- The continuation density in native coordinates. -/
theorem continuationRawDensity_eq (K : ContinuationData form) (v : R2 → M) (z : R2) :
    continuationRawDensity K v z = form.eval₂ (v z) (mfderiv IR I v z (1, 0))
      (mfderiv IR I v z (0, 1) -
        form.hamiltonianVectorField (fun x ↦ K.hamiltonian (z, x)) (v z)) := by
  rw [continuationRawDensity, SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- The endpoint density in native coordinates. -/
theorem stripRawDensity_eq (A : StripData form) (v : R2 → M) (z : R2) :
    stripRawDensity A v z = form.eval₂ (v z) (mfderiv IR I v z (1, 0))
      (mfderiv IR I v z (0, 1) -
        form.hamiltonianVectorField (fun x ↦ A.hamiltonian (z.2, x)) (v z)) := by
  rw [stripRawDensity, SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- On an exact collar the continuation equation is the endpoint equation. -/
theorem stripEquationAt_of_exactOnStripData {K : ContinuationData form} {A : StripData form}
    {T : Set ℝ} (hK : K.ExactOnStripData A T) {v : R2 → M} {z : R2} (hz : z.1 ∈ T)
    (h : ContinuationEquationAt K v z) : StripEquationAt A v z := by
  rw [continuationEquationAt_iff] at h
  rw [stripEquationAt_iff]
  have hH : (fun x ↦ K.hamiltonian (z, x)) = (fun x ↦ A.hamiltonian (z.2, x)) :=
    funext fun x ↦ hK.hamiltonian z.1 hz z.2 x
  have hJ : K.complexStructure.tangentEndomorphism (z, v z) =
      A.complexStructure.tangentEndomorphism (z.2, v z) :=
    hK.complexStructure z.1 hz z.2 (v z)
  rw [hH, hJ] at h
  exact h

/-- On an exact collar the continuation density is the endpoint density. -/
theorem density_of_exactOnStripData {K : ContinuationData form} {A : StripData form}
    {T : Set ℝ} (hK : K.ExactOnStripData A T) (v : R2 → M) {z : R2} (hz : z.1 ∈ T) :
    continuationRawDensity K v z = stripRawDensity A v z := by
  have hH : (fun x ↦ K.hamiltonian (z, x)) = (fun x ↦ A.hamiltonian (z.2, x)) :=
    funext fun x ↦ hK.hamiltonian z.1 hz z.2 x
  rw [continuationRawDensity_eq, stripRawDensity_eq, hH]

/-- The intrinsic equation only depends on the germ of the map. -/
theorem stripEquationAt_congr {A : StripData form} {u₁ u₂ : R2 → M} {z : R2}
    (h : u₁ =ᶠ[𝓝 z] u₂) : StripEquationAt A u₁ z ↔ StripEquationAt A u₂ z := by
  have h1 : u₁ z = u₂ z := h.eq_of_nhds
  have hs : (mfderiv IR I u₁ z (1, 0) : E) = mfderiv IR I u₂ z (1, 0) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (1, 0)
  have ht : (mfderiv IR I u₁ z (0, 1) : E) = mfderiv IR I u₂ z (0, 1) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (0, 1)
  rw [stripEquationAt_iff, stripEquationAt_iff, hs, ht, h1]

/-- The intrinsic density only depends on the germ of the map. -/
theorem stripRawDensity_congr {A : StripData form} {u₁ u₂ : R2 → M} {z : R2}
    (h : u₁ =ᶠ[𝓝 z] u₂) : stripRawDensity A u₁ z = stripRawDensity A u₂ z := by
  have h1 : u₁ z = u₂ z := h.eq_of_nhds
  have hs : (mfderiv IR I u₁ z (1, 0) : E) = mfderiv IR I u₂ z (1, 0) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (1, 0)
  have ht : (mfderiv IR I u₁ z (0, 1) : E) = mfderiv IR I u₂ z (0, 1) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (0, 1)
  rw [stripRawDensity_eq, stripRawDensity_eq, hs, ht, h1]

/-- For a compactified square, the intrinsic endpoint equation is the native residual equation. -/
theorem residual_eq_zero_iff_intrinsic (A : StripData form)
    (m : C(ChordInterval × ChordInterval, M)) (z : R2) :
    (mfderiv IR I (stripMap m) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap m z) (stripTimeDerivative A m z) = 0) ↔
      StripEquationAt A (stripMap m) z := by
  rw [stripEquationAt_iff]
  rfl

/-- For a compactified square the intrinsic density is the native strip density. -/
theorem stripDensity_eq_stripRawDensity (A : StripData form)
    (m : C(ChordInterval × ChordInterval, M)) (z : R2) :
    stripDensity A m z = stripRawDensity A (stripMap m) z := by
  rw [stripRawDensity_eq]
  rfl

/-- For a compactified square the intrinsic continuation density is the native continuation
density. -/
theorem continuationDensity_eq_continuationRawDensity (K : ContinuationData form)
    (m : C(ChordInterval × ChordInterval, M)) (z : R2) :
    continuationDensity K m z = continuationRawDensity K (stripMap m) z := by
  rw [continuationRawDensity_eq]
  rfl

/-- For zero Hamiltonian, the endpoint equation reads `∂ₜ v = J_t ∂ₛ v`. -/
theorem time_eq_of_zeroH {A : StripData form}
    (hA : ∀ t x, A.hamiltonian (t, x) = 0) {v : R2 → M} {z : R2}
    (h : StripEquationAt A v z) :
    mfderiv IR I v z (0, 1) =
      A.complexStructure.tangentEndomorphism (z.2, v z) (mfderiv IR I v z (1, 0)) := by
  have hX : (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 := funext fun x ↦ hA z.2 x
  rw [stripEquationAt_iff, hX, SmoothTwoForm.hamiltonianVectorField_const] at h
  simp only [Pi.zero_apply, sub_zero] at h
  have h' := congrArg (A.complexStructure.tangentEndomorphism (z.2, v z))
    (eq_neg_of_add_eq_zero_left h)
  rw [map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    neg_neg] at h'
  exact h'.symm

/-- For zero Hamiltonian, the endpoint equation makes the density the tame square of the
longitudinal derivative. -/
theorem stripRawDensity_eq_of_zeroH {A : StripData form}
    (hA : ∀ t x, A.hamiltonian (t, x) = 0) {v : R2 → M} {z : R2}
    (h : StripEquationAt A v z) :
    stripRawDensity A v z = form.eval₂ (v z) (mfderiv IR I v z (1, 0))
      (A.complexStructure.tangentEndomorphism (z.2, v z) (mfderiv IR I v z (1, 0))) := by
  have hX : (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 := funext fun x ↦ hA z.2 x
  have ht := time_eq_of_zeroH hA h
  rw [stripRawDensity_eq, hX, SmoothTwoForm.hamiltonianVectorField_const]
  simp only [Pi.zero_apply, sub_zero]
  rw [ht]

/-- For zero Hamiltonian the endpoint density is nonnegative wherever the equation holds. -/
theorem stripRawDensity_nonneg_of_zeroH {A : StripData form}
    (hA : ∀ t x, A.hamiltonian (t, x) = 0) {v : R2 → M} {z : R2}
    (h : StripEquationAt A v z) : 0 ≤ stripRawDensity A v z := by
  rw [stripRawDensity_eq_of_zeroH hA h]
  by_cases h0 : mfderiv IR I v z (1, 0) = 0
  · rw [h0, map_zero, SmoothBundleForm.eval₂_self]
  · exact (A.tame _ _ _ h0).le

end JainFirst.Unconditional.ContinuationChordEnds
