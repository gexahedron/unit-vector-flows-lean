module

public import JainFirst.PaperFaithful.Pearl2.TrineAxialAffineCoordinates
public import JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
import all JainFirst.PaperFaithful.Pearl2.TrineAxialAffineCoordinates
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
import all JainFirst.Floer.Triangle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-! The affine target coefficients of the physical product structure
are exactly the constant complex structure of the weak linearization. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "V" => TrineComplexCoordinates

private theorem axialAffineChart_pseudoholomorphicAt (i : Fin 3) {p : TrineProduct}
    (hp : p ∈ (axialAffineChart i).source) :
    IsPseudoholomorphicAt triangleProductStructure (SmoothAlmostComplexStructure.ofComplexManifold V V)
      (axialAffineChart i) p := by
  let R := triangleProjectiveRotation (normalizeRotation i)
  let J := triangleProductStructure
  have hp' : triangleCoordinates (R.symm p) ∈ (triangleProductChart i).source :=
    (axialAffineChart_source i p).1 hp
  have hR : SmoothAlmostComplexStructure.pullback R J = J :=
    pullback_triangleProjectiveRotation_triangleProductStructure _
  have hRs : SmoothAlmostComplexStructure.pullback R.symm J = J := calc
    _ = SmoothAlmostComplexStructure.pullback R.symm (SmoothAlmostComplexStructure.pullback R J) :=
      congrArg (SmoothAlmostComplexStructure.pullback R.symm) hR.symm
    _ = SmoothAlmostComplexStructure.pullback (R.symm.trans R) J :=
      (SmoothAlmostComplexStructure.pullback_trans _ _ _).symm
    _ = J := by rw [Diffeomorph.symm_trans_self, SmoothAlmostComplexStructure.pullback_refl]
  have h₁ : IsPseudoholomorphicAt J J R.symm p := by
    apply isPseudoholomorphicAt_iff_mfderiv.2
    refine ⟨R.symm.mdifferentiable (by simp) p, fun w ↦ ?_⟩
    simpa only [hRs] using SmoothAlmostComplexStructure.mfderiv_pullback_apply R.symm J p w
  let K := SmoothAlmostComplexStructure.ofComplexManifold V RiemannTrineProduct
  have h₂ : IsPseudoholomorphicAt J K triangleCoordinates (R.symm p) :=
    isPseudoholomorphicAt_iff_mfderiv.2 ⟨triangleCoordinates.mdifferentiable (by simp) _,
      SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
  have h₃ : IsPseudoholomorphicAt K (SmoothAlmostComplexStructure.ofComplexManifold V V)
      (triangleProductChart i) (triangleCoordinates (R.symm p)) :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2 ((contMDiffAt_of_mem_maximalAtlas
      (complexAffine_mem i) hp').mdifferentiableAt (by simp))
  have h : IsPseudoholomorphicAt J (SmoothAlmostComplexStructure.ofComplexManifold V V)
      ((triangleProductChart i) ∘ triangleCoordinates ∘ R.symm) p :=
    IsPseudoholomorphicAt.comp (u := triangleCoordinates ∘ R.symm) h₃ (h₂.comp h₁)
  have hRead : (axialAffineChart i : TrineProduct → V) =
      (triangleProductChart i) ∘ triangleCoordinates ∘ R.symm := by
    funext z
    rfl
  rw [hRead]
  exact h

/-- The pushed-forward ambient product structure is standard throughout
the actual affine target chart used by the normalized Sobolev equation. -/
theorem axialAffineChart_productCoefficient (i : Fin 3) (x : V) :
    triangleProductStructure.chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x =
      standardComplexEndomorphism := by
  let ψ := axialAffineChart i
  have hx : x ∈ ψ.target := by simp [ψ, axialAffineChart_target]
  have hp := ψ.map_target hx
  have hψ := axialAffineChart_pseudoholomorphicAt i hp
  have hD := ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hx
  apply ContinuousLinearMap.ext
  intro w
  rw [← SmoothAlmostComplexStructure.toContMDiff_chartPushforward (n := (⊤ : ℕ∞)),
    ContMDiffAlmostComplexStructure.chartPushforward_apply]
  simp only [SmoothAlmostComplexStructure.toContMDiff_apply,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  let p := ψ.symm.toPartialEquiv x
  let w' := mfderiv 𝓘(ℝ, V) triangleModel ψ.symm x w
  change mfderiv triangleModel 𝓘(ℝ, V) ψ p (triangleProductStructure p w') = _
  have h := hψ.mfderiv_apply_commute w'
  refine h.trans ?_
  have hstd := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := V) (ψ p)
    (mfderiv triangleModel 𝓘(ℝ, V) ψ p w')
  refine hstd.trans ?_
  exact congrArg (fun z : V ↦ Complex.I • z) (hD w)

end JainFirst.PaperFaithful.Pearl2.Incidence
