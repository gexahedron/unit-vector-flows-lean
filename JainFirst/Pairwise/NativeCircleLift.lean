module

public import JainFirst.Pairwise.NativeLiftedEdgeCollar
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.SphereCylinder

/-- The actual circle exponential is a smooth local diffeomorphism. -/
theorem circleExp_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ Circle.exp := by
  intro t
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiff_circleExp.contMDiffOn) isOpen_univ (mem_univ t)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ))) (by simp)
    (injective_mfderiv_circleExp t) (by simp)

/-- The native open height interval, with the inherited smooth structure. -/
def heightDomain : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

/-- The actual sphere cylinder is smooth on its global circle domain. -/
theorem contMDiff_circlePoint :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞
      (fun z : heightDomain × Circle => point z.1 z.2) := by
  apply (circleExp_isLocalDiffeomorph.contMDiff_comp_prodMap_iff
    Circle.exp_surjective le_rfl).mp
  let a : heightDomain × ℝ → angleDomain := fun z => ⟨(z.2, z.1), z.1.property⟩
  have ha : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Plane) ∞ a := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff angleDomain a).mp
    change ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Plane) ∞
      (fun z : heightDomain × ℝ => (z.2, (z.1 : ℝ)))
    have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : heightDomain → ℝ) :=
      contMDiff_subtype_val
    have hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (Prod.fst : heightDomain × ℝ → heightDomain) := contMDiff_fst
    exact contMDiff_snd.prodMk_space (hh.comp hf)
  have he : (fun z : heightDomain × Circle => point z.1 z.2) ∘
      Prod.map id Circle.exp = nativeAnglePoint ∘ a := by
    funext z
    apply Subtype.ext
    exact (angleVector_eq_point z.2 z.1).symm
  rw [he]
  exact contMDiff_nativeAnglePoint.comp ha

end JainFirst.Pairwise.SphereCylinder
