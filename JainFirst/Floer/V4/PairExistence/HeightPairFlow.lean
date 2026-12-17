module

public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.RegularValue.Open
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.SphereProduct
import all TauCeti.Geometry.Manifold.RegularValue

/-!
# Parameters for actual strip time-one maps

Each member of the family uses the sum of the independent sphere heights and
keeps the reference strip's almost complex structure. At zero, the derivative
in the height parameters is the Hamiltonian field of the direction. It fills
each ambient tangent space. Openness and compactness give a single neighbourhood
of zero on which the parameter evaluations are submersive at every point.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {D : Type} [Fintype D]

local notation "P" => D → Vec3
local notation "S" => D → UnitSphere
local notation "T" => D → EuclideanSpace ℝ (Fin 2)
local notation "Iₛ" => sphereProductModel D
local notation "Iₚ" => 𝓘(ℝ, D → Vec3)
local notation "σ" => sphereProductForm D

/-- The strip with autonomous height Hamiltonian and the prescribed reference J. -/
@[expose] def sphereHeightStripData (reference : StripData σ) (a : P) : StripData σ :=
  { reference with hamiltonian := ⟨fun z : ℝ × S ↦ sphereProductHeight a z.2,
      contMDiff_sphereProductHeight.comp (contMDiff_const.prodMk contMDiff_snd)⟩ }

theorem sphereHeightStripData_complexStructure (reference : StripData σ) (a : P) :
    (sphereHeightStripData reference a).complexStructure = reference.complexStructure :=
  rfl

private def sphereHeightField (a : P) (x : S) : TangentSpace Iₛ x :=
  (σ).hamiltonianVectorField (sphereProductHeight a) x

private theorem smooth_sphereHeightField :
    ContMDiff ((Iₚ).prod Iₛ) (Iₛ).tangent ∞
      (fun z : P × S ↦ (⟨z.2, sphereHeightField z.1 z.2⟩ : TangentBundle Iₛ S)) := by
  unfold sphereHeightField
  have hH : ContMDiff ((Iₚ).prod Iₛ) 𝓘(ℝ) (∞ + 1)
      (uncurry (sphereProductHeight (D := D))) := by
    simpa using (contMDiff_sphereProductHeight (D := D))
  exact (sphereProductForm_isSymplectic D).isNondegenerate.contMDiff_hamiltonianVectorField_uncurry
    (by simp) hH

private theorem smooth_sphereHeightField_fixed (a : P) :
    ContMDiff Iₛ (Iₛ).tangent 1
      (fun x : S ↦ (⟨x, sphereHeightField a x⟩ : TangentBundle Iₛ S)) :=
  (smooth_sphereHeightField.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)

private theorem complete_sphereHeightField (a : P) : IsCompleteVectorField (sphereHeightField a) :=
  isCompleteVectorField_of_compactSpace (smooth_sphereHeightField_fixed a)

/-- Scaling a height parameter runs its actual autonomous flow at the scaled speed. -/
private theorem chordFlow_sphereHeightStripData_smul (reference : StripData σ)
    (a : P) (r s t : ℝ) (x : S) :
    chordFlow (sphereHeightStripData reference (r • a)) s t x =
      flowOf (sphereHeightField a) ((t - s) * r) x := by
  have hv : chordVectorField (sphereHeightStripData reference (r • a)) =
      fun _ ↦ r • sphereHeightField a := by
    funext u y
    change (σ).hamiltonianVectorField (sphereProductHeight (r • a)) y =
      r • (σ).hamiltonianVectorField (sphereProductHeight a) y
    rw [sphereProductHeight_smul, SmoothTwoForm.hamiltonianVectorField_const_smul]
  unfold chordFlow
  rw [hv, timeDependentFlowOf_const_smul (smooth_sphereHeightField_fixed a)
    (complete_sphereHeightField a)]

/-- Joint smoothness of the actual endpoint map in height parameters and initial point. -/
theorem contMDiff_chordFlow_sphereHeightStripData (reference : StripData σ) :
    ContMDiff ((Iₚ).prod Iₛ) Iₛ ∞
      (fun z : P × S ↦ chordFlow (sphereHeightStripData reference z.1) 0 1 z.2) := by
  have he (a : P) (x : S) :
      chordFlow (sphereHeightStripData reference a) 0 1 x = flowOf (sphereHeightField a) 1 x := by
    simpa using chordFlow_sphereHeightStripData_smul reference a 1 0 1 x
  simp only [he]
  intro z
  have h : ContMDiffAt ((Iₚ).prod (𝓘(ℝ).prod Iₛ)) Iₛ ∞
      (fun q : P × ℝ × S ↦ flowOf (sphereHeightField q.1) q.2.1 q.2.2)
      (z.1, (1 : ℝ), z.2) :=
    contMDiffAt_flowOf_param (n := ⊤) (by simp) smooth_sphereHeightField
      ((complete_sphereHeightField z.1).mem_flowDomain 1 z.2)
  exact h.comp z (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd))

/-- The parameter derivative at zero is precisely the Hamiltonian field of the direction. -/
theorem mfderiv_chordFlow_sphereHeightStripData_zero (reference : StripData σ)
    (x : S) (a : P) :
    mfderiv Iₚ Iₛ (fun b : P ↦ chordFlow (sphereHeightStripData reference b) 0 1 x) 0 a =
      (σ).hamiltonianVectorField (sphereProductHeight a) x := by
  let F : P → S := fun b ↦ chordFlow (sphereHeightStripData reference b) 0 1 x
  have hF : MDifferentiableAt Iₚ Iₛ F 0 :=
    ((contMDiff_chordFlow_sphereHeightStripData reference).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hline : HasMFDerivAt 𝓘(ℝ) Iₚ (fun t : ℝ ↦ t • a) 0
      (ContinuousLinearMap.toSpanSingleton ℝ a) := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const a).hasFDerivAt.hasMFDerivAt
  have he : F ∘ (fun t : ℝ ↦ t • a) = fun t ↦ flowOf (sphereHeightField a) t x := by
    funext t
    simp only [F, comp_apply, chordFlow_sphereHeightStripData_smul, sub_zero, one_mul]
  have hd := mfderiv_comp (0 : ℝ) (by simpa using hF) hline.mdifferentiableAt
  rw [he, hline.mfderiv] at hd
  have hvel := mfderiv_flowOf_trajectory_zero_apply (smooth_sphereHeightField_fixed a) x 1
  rw [hd] at hvel
  have hzero : (0 : ℝ) • a = (0 : P) := zero_smul _ _
  have hone : ContinuousLinearMap.toSpanSingleton ℝ a (1 : ℝ) = a := one_smul ℝ a
  change mfderiv Iₚ Iₛ F ((0 : ℝ) • a)
    (ContinuousLinearMap.toSpanSingleton ℝ a (1 : ℝ)) = (1 : ℝ) • sphereHeightField a x at hvel
  rw [hzero, hone, one_smul] at hvel
  exact hvel

/-- A single neighbourhood of zero works for all initial points of the compact product. -/
theorem exists_isOpen_sphereHeightStripData_submersive (reference : StripData σ) :
    ∃ U : Set P, IsOpen U ∧ (0 : P) ∈ U ∧ ∀ a ∈ U, ∀ x : S,
      Surjective (mfderiv Iₚ Iₛ
        (fun b : P ↦ chordFlow (sphereHeightStripData reference b) 0 1 x) a) := by
  let F : P × S → S :=
    fun z ↦ chordFlow (sphereHeightStripData reference z.1) 0 1 z.2
  let Φ : P × S → S × S := fun z ↦ (F z, z.2)
  have hF := contMDiff_chordFlow_sphereHeightStripData reference
  have hΦ : ContMDiff ((Iₚ).prod Iₛ) ((Iₛ).prod Iₛ) ∞ Φ := hF.prodMk contMDiff_snd
  have hder (a : P) (x : S) (v : P) :
      mfderiv Iₚ Iₛ (fun b : P ↦ F (b, x)) a v =
        mfderiv ((Iₚ).prod Iₛ) Iₛ F (a, x) (v, 0) := by
    have h := mfderiv_comp_apply a (hF.mdifferentiableAt (by simp) (x := (a, x)))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const] at h
    exact h
  have hΦ_eval (a : P) (x : S) (v : P) (w : TangentSpace Iₛ x) :
      mfderiv ((Iₚ).prod Iₛ) ((Iₛ).prod Iₛ) Φ (a, x) (v, w) =
        (mfderiv ((Iₚ).prod Iₛ) Iₛ F (a, x) (v, w), w) := by
    unfold Φ
    rw [mfderiv_prodMk (hF.mdifferentiableAt (by simp)) mdifferentiableAt_snd, mfderiv_snd]
    rfl
  have hzero (x : S) : IsRegularPoint ((Iₚ).prod Iₛ) ((Iₛ).prod Iₛ) Φ (0, x) := by
    intro y
    let L : (P × T) →L[ℝ] T := mfderiv ((Iₚ).prod Iₛ) Iₛ F (0, x)
    have hs : Surjective (fun v : P ↦ L (v, 0)) := by
      intro u
      obtain ⟨a, ha⟩ := surjective_hamiltonianVectorField_sphereProductHeight x u
      exact ⟨a, (hder 0 x a).symm.trans
        ((mfderiv_chordFlow_sphereHeightStripData_zero reference x a).trans ha)⟩
    obtain ⟨v, hv⟩ := hs (y.1 - L (0, y.2))
    refine ⟨(v, y.2), ?_⟩
    rw [hΦ_eval]
    apply Prod.ext
    · change L (v, y.2) = y.1
      have hadd : (v, y.2) = (v, (0 : T)) + ((0 : P), y.2) := by simp
      calc
        L (v, y.2) = L (v, 0) + L (0, y.2) := by rw [← map_add, ← hadd]
        _ = y.1 := by rw [show L (v, 0) = _ from hv, sub_add_cancel]
    · rfl
  obtain ⟨U, W, hU, -, h0, hUW, hreg⟩ :=
    generalized_tube_lemma (s := ({0} : Set P)) (t := (univ : Set S))
      isCompact_singleton isCompact_univ (isOpen_setOf_isRegularPoint hΦ (by simp))
      (fun ⟨a, x⟩ h ↦ by
        have ha : a = 0 := h.1
        subst a
        exact hzero x)
  refine ⟨U, hU, h0 (mem_singleton 0), fun a ha x u ↦ ?_⟩
  have h : IsRegularPoint ((Iₚ).prod Iₛ) ((Iₛ).prod Iₛ) Φ (a, x) :=
    hreg ⟨ha, hUW (mem_univ x)⟩
  obtain ⟨⟨v, w⟩, hv⟩ := h (u, 0)
  rw [hΦ_eval] at hv
  have hw : w = 0 := congrArg Prod.snd hv
  subst w
  exact ⟨v, (hder a x v).trans (congrArg Prod.fst hv)⟩

end JainFirst.Floer.V4
