module

public import JainFirst.Pairwise.NativeEdgePolarCompletion
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.SphereCylinder

/-- The nonpolar sphere cylinder, with its native circular source. -/
def nativeCirclePoint (p : heightDomain × Circle) : UnitSphere := point p.1 p.2

/-- The real height/angle ordering differs from the native angular chart only
by a smooth coordinate permutation. -/
def heightAngleDiffeomorph : (heightDomain × ℝ) ≃ₘ⟮𝓘(ℝ).prod 𝓘(ℝ),
    𝓘(ℝ, Plane)⟯ angleDomain where
  toEquiv :=
    { toFun := fun p => ⟨(p.2, p.1), p.1.property⟩
      invFun := fun p => (⟨(p : Plane).2, p.property⟩, (p : Plane).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  contMDiff_toFun := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff angleDomain _).mp
    have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : heightDomain → ℝ) :=
      contMDiff_subtype_val
    exact contMDiff_snd.prodMk_space (hv.comp contMDiff_fst)
  contMDiff_invFun := by
    have hz : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (Subtype.val : angleDomain → Plane) := contMDiff_subtype_val
    have hh : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ) ∞
        (fun p : angleDomain => (⟨(p : Plane).2, p.property⟩ : heightDomain)) := by
      apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
      exact contDiff_snd.contMDiff.comp hz
    exact hh.prodMk (contDiff_fst.contMDiff.comp hz)

/-- The already computed native sphere area identity gives nonsingular
angular coordinates; the source and target both have dimension two. -/
theorem nativeAnglePoint_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, Plane) (𝓡 2) ∞ nativeAnglePoint := by
  intro p
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    contMDiff_nativeAnglePoint.contMDiffOn isOpen_univ (mem_univ p)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Plane))) (by simp)
    (nativeAnglePoint_mfderiv_injective p) (by simp [Plane])

/-- The native circular coordinates are a smooth local diffeomorphism on the
whole nonpolar sphere, including across every longitude cut. -/
theorem nativeCirclePoint_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ nativeCirclePoint := by
  let c : heightDomain × ℝ → heightDomain × Circle := Prod.map id Circle.exp
  have hc : IsLocalDiffeomorph (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓡 1)) ∞ c :=
    (Diffeomorph.refl 𝓘(ℝ) heightDomain ∞).isLocalDiffeomorph.prodMap
      circleExp_isLocalDiffeomorph
  have he : nativeCirclePoint ∘ c = nativeAnglePoint ∘ heightAngleDiffeomorph := by
    funext p
    apply Subtype.ext
    exact (angleVector_eq_point p.2 p.1).symm
  intro p
  obtain ⟨a, rfl⟩ := Function.surjective_id.prodMap Circle.exp_surjective p
  apply (hc a).comp_iff_right.mp
  rw [he]
  exact (heightAngleDiffeomorph.isLocalDiffeomorph a).comp
    (𝓡 2) UnitSphere (nativeAnglePoint_isLocalDiffeomorph _)

/-- The transition from height/longitude coordinates to the sphere is an open
embedding, with the explicit previously constructed inverse. -/
theorem nativeCirclePoint_isOpenEmbedding : Topology.IsOpenEmbedding nativeCirclePoint :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    nativeCirclePoint_isLocalDiffeomorph.contMDiff.continuous
    (Topology.IsEmbedding.subtypeVal.comp homeomorph.isEmbedding).injective
    nativeCirclePoint_isLocalDiffeomorph.isOpenMap

/-- The open embedding has exactly the sphere with its two poles removed as image. -/
theorem nativeCirclePoint_range : Set.range nativeCirclePoint =
    {p : UnitSphere | (p : Vec3) 2 ∈ Ioo (-1 : ℝ) 1} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact q.1.property
  · intro hp
    obtain ⟨q, hq⟩ := homeomorph.surjective (⟨p, hp⟩ : Nonpolar)
    exact ⟨q, congrArg Subtype.val hq⟩

/-- The cylinder map is a native diffeomorphism onto its open image. -/
def nativeCirclePointDiffeomorph :=
  nativeCirclePoint_isLocalDiffeomorph.diffeomorphOfInjective
    nativeCirclePoint_isOpenEmbedding.injective

/-- Height reversal is a diffeomorphism of the native open height interval. -/
def negHeightDiffeomorph : heightDomain ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ heightDomain where
  toEquiv :=
    { toFun := EdgeCircleLift.negHeight
      invFun := EdgeCircleLift.negHeight
      left_inv := fun p => Subtype.ext (neg_neg (p : ℝ))
      right_inv := fun p => Subtype.ext (neg_neg (p : ℝ)) }
  contMDiff_toFun := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
    exact contMDiff_subtype_val.neg
  contMDiff_invFun := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
    exact contMDiff_subtype_val.neg

/-- The literal change of parameters on a punctured polar cap. -/
def polarOverlapPoint (p : heightDomain × Circle) : UnitSphere :=
  point (EdgeCircleLift.negHeight p.1) p.2

/-- The change from the nonpolar bundle coordinates to the sphere parameter
of the product cap is a native smooth local diffeomorphism. -/
theorem polarOverlapPoint_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ polarOverlapPoint := by
  let d := negHeightDiffeomorph.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)
  have he : polarOverlapPoint = nativeCirclePoint ∘ d := by
    funext p
    simp only [Function.comp_apply]
    rfl
  rw [he]
  intro p
  exact (d.isLocalDiffeomorph p).comp (𝓡 2) UnitSphere
    (nativeCirclePoint_isLocalDiffeomorph _)

/-- The polar overlap is an open embedding, not merely a smooth map. -/
theorem polarOverlapPoint_isOpenEmbedding : Topology.IsOpenEmbedding polarOverlapPoint := by
  let d := negHeightDiffeomorph.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)
  have he : polarOverlapPoint = nativeCirclePoint ∘ d := by
    funext p
    simp only [Function.comp_apply]
    rfl
  rw [he]
  exact nativeCirclePoint_isOpenEmbedding.comp d.toHomeomorph.isOpenEmbedding

end JainFirst.Pairwise.SphereCylinder
