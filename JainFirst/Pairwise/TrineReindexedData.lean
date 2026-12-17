module

public import JainFirst.Pairwise.TrineProductReindex
public import JainFirst.Floer.StripCore
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Concrete transport of actual ordinary Floer data along the three-sphere
coordinate regrouping. The structure may vary with strip time. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineReindex

open Floer

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)

set_option backward.isDefEq.respectTransparency false

variable (D : StripData trineProductForm)

/-- Conjugate the actual time-dependent structure by the coordinate derivative. -/
def piComplexFamily :
    ContMDiffAlmostComplexStructureFamily Iπ (Fin 3 → UnitSphere) 𝓘(ℝ) ℝ ⊤ :=
  ContMDiffAlmostComplexStructureFamily.ofContMDiff
    (fun q ↦ (SmoothAlmostComplexStructure.pullback coordinateDiffeomorph
      (D.complexStructure.freezeSmooth q.1)).toEndomorphism q.2)
    (SmoothAlmostComplexStructure.contMDiff_pullback_family coordinateDiffeomorph (by
      simpa only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
        ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
        using D.complexStructure.contMDiff))
    (by
      intro q v
      let J := SmoothAlmostComplexStructure.pullback coordinateDiffeomorph
        (D.complexStructure.freezeSmooth q.1)
      have h := congrArg (fun A : TangentSpace Iπ q.2 →L[ℝ] TangentSpace Iπ q.2 ↦ A v)
        (J.square_neg q.2)
      simpa only [ContinuousLinearMap.comp_apply,neg_apply,
        ContinuousLinearMap.id_apply] using h)

/-- The actual native derivative intertwines the transported structures. -/
theorem piComplexFamily_transport (t : ℝ) (x : Fin 3 → UnitSphere)
    (v : TangentSpace Iπ x) :
    mfderiv Iπ I₃ toTuple x ((piComplexFamily D).tangentEndomorphism (t,x) v) =
      D.complexStructure.tangentEndomorphism (t,toTuple x) (mfderiv Iπ I₃ toTuple x v) := by
  change mfderiv Iπ I₃ toTuple x
    ((SmoothAlmostComplexStructure.pullback coordinateDiffeomorph
      (D.complexStructure.freezeSmooth t)) x v) = _
  rw [show (toTuple : (Fin 3 → UnitSphere) → TrineProduct) = coordinateDiffeomorph from rfl,
    SmoothAlmostComplexStructure.mfderiv_pullback_apply]
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth,
    ContMDiffAlmostComplexStructure.toSmooth_apply,
    ContMDiffAlmostComplexStructureFamily.freeze_apply]

/-- The concrete reindexing transports a genuine compatible strip datum. -/
def piData : StripData (sphereProductForm (Fin 3)) where
  hamiltonian := ⟨fun q : ℝ × (Fin 3 → UnitSphere) ↦ D.hamiltonian (q.1,toTuple q.2),
    D.hamiltonian.contMDiff.comp (contMDiff_fst.prodMk
      (contMDiff_toTuple.comp contMDiff_snd))⟩
  complexStructure := piComplexFamily D
  tame := by
    intro t x v hv
    have hinj := (coordinateDiffeomorph.isInvertible_mfderiv (by simp) (x := x)).injective
    change Function.Injective (mfderiv Iπ I₃ toTuple x) at hinj
    have hn : mfderiv Iπ I₃ toTuple x v ≠ 0 := by
      intro hzero
      apply hv
      exact hinj (by simpa only [map_zero] using hzero)
    have h := D.tame t (toTuple x) (mfderiv Iπ I₃ toTuple x v) hn
    rw [← piComplexFamily_transport D t x v,toTuple_area] at h
    exact h
  invariant := by
    intro t x v w
    rw [← toTuple_area,piComplexFamily_transport,piComplexFamily_transport,
      D.invariant,toTuple_area]

@[simp] theorem piData_hamiltonian (t : ℝ) (x : Fin 3 → UnitSphere) :
    (piData D).hamiltonian (t,x) = D.hamiltonian (t,toTuple x) := rfl

/-- Naturality for the literal complex structure in the transported strip datum. -/
theorem piData_structure (t : ℝ) (x : Fin 3 → UnitSphere) (v : TangentSpace Iπ x) :
    mfderiv Iπ I₃ toTuple x ((piData D).complexStructure.tangentEndomorphism (t,x) v) =
      D.complexStructure.tangentEndomorphism (t,toTuple x) (mfderiv Iπ I₃ toTuple x v) :=
  piComplexFamily_transport D t x v

/-- The actual Hamiltonian vector field is carried by the coordinate derivative. -/
theorem piData_hamiltonianVectorField (t : ℝ) (x : Fin 3 → UnitSphere) :
    mfderiv Iπ I₃ toTuple x
      ((sphereProductForm (Fin 3)).hamiltonianVectorField
        (fun y ↦ (piData D).hamiltonian (t,y)) x) =
      trineProductForm.hamiltonianVectorField (fun p ↦ D.hamiltonian (t,p)) (toTuple x) := by
  have hσ₃ : trineProductForm.IsNondegenerate :=
    (isSymplectic_sphereAreaForm.prod
      (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm)).isNondegenerate
  exact (sphereProductForm_isSymplectic (Fin 3)).isNondegenerate.mfderiv_hamiltonianVectorField_comp
    hσ₃ contMDiff_toTuple toTuple_mpullback
    (coordinateDiffeomorph.isInvertible_mfderiv (by simp) (x := x)).surjective
    ((D.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp))

end JainFirst.Pairwise.TrineReindex
