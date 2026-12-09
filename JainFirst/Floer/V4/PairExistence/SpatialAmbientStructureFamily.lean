module

public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all TauCeti.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Joint smoothness of the actual ambient extension with an arbitrary Banach parameter. -/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M A Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

local notation "Iₐ" => 𝓘(ℝ, A)
local notation "Iλ" => 𝓘(ℝ, Λ)
local notation "Iλₜ" => 𝓘(ℝ, Λ × (ℝ × A))
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤

/-- The actual jointly smooth target-time tangent bundle section furnished by
the Banach parameter family. -/
def JointStripComplexSmooth (J : Λ → JType) : Prop :=
  ContMDiff (ModelWithCorners.prod Iλ (𝓘(ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun q : Λ × (ℝ × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      q.2.2 ((J q.1).tangentEndomorphism q.2))

/-- The literal ambient extension keeps the same normalization and the same
manifold tangent action for every parameter. Joint smoothness does not require
a finite-dimensional parameter space. -/
theorem contDiffOn_spatialAmbientStructure_family
    (i : M → A) (normalize : A → M) (J : Λ → JType) (hJ : JointStripComplexSmooth J)
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I Iₐ ∞ i)
    (hN : ContMDiffOn Iₐ I ∞ normalize U) :
    ContDiffOn ℝ ∞
      (fun q : Λ × (ℝ × A) ↦ spatialAmbientStructure i normalize (J q.1) q.2)
      (univ ×ˢ (univ ×ˢ U)) := by
  let S : Set (Λ × (ℝ × A)) := univ ×ˢ (univ ×ˢ U)
  apply contDiffOn_clm_apply.2
  intro w
  let v (y : A) : TangentBundle Iₐ A := ⟨y, w⟩
  have hv : ContMDiff Iₐ (ModelWithCorners.tangent Iₐ) ∞ v :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const Iₐ w ∞
  have hNw : ContMDiffOn Iₐ I.tangent ∞
      (fun y : A ↦ (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M)) U := by
    have hd := (hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
      hv.contMDiffOn (fun _ hy ↦ hy)
    refine hd.congr fun y hy ↦ ?_
    change (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M) =
      ⟨normalize y, mfderivWithin Iₐ I normalize U y w⟩
    rw [mfderivWithin_of_isOpen hU hy]
  have hp : MapsTo (fun q : Λ × (ℝ × A) ↦ q.2.2) S U := fun _ hs ↦ hs.2.2
  have hproj : ContMDiffOn Iλₜ Iₐ ∞ (fun q : Λ × (ℝ × A) ↦ q.2.2) S :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.contMDiffOn
  have ht : ContMDiffOn Iλₜ 𝓘(ℝ) ∞ (fun q : Λ × (ℝ × A) ↦ q.2.1) S :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.contMDiffOn
  have hΛ : ContMDiffOn Iλₜ Iλ ∞ (fun q : Λ × (ℝ × A) ↦ q.1) S :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hx : ContMDiffOn Iλₜ I ∞ (fun q : Λ × (ℝ × A) ↦ normalize q.2.2) S :=
    hN.comp hproj hp
  have hJ' := hJ.comp_contMDiffOn (hΛ.prodMk (ht.prodMk hx))
  have hV := hNw.comp hproj hp
  have hW := hJ'.clm_bundle_apply hV
  have hOut := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn hW
  refine hOut.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2.2)
    ((J q.1).tangentEndomorphism (q.2.1, normalize q.2.2)
      (mfderiv Iₐ I normalize q.2.2 w))).symm

variable (D : Type) [Fintype D]

local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D

/-- The actual normalizing ambient structure for the finite sphere product
is jointly smooth with the chosen Banach parameter. -/
theorem contDiffOn_roundSpatialAmbientStructure_family
    (J : Λ → ContMDiffAlmostComplexStructureFamily Iₛ (D → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (hJ : JointStripComplexSmooth J) :
    ContDiffOn ℝ ∞
      (fun q : Λ × (ℝ × Ambient) ↦ roundSpatialAmbientStructure D (J q.1) q.2)
      (univ ×ˢ (univ ×ˢ (sphereProductAmbientOpen D : Set Ambient))) :=
  contDiffOn_spatialAmbientStructure_family _ _ J hJ (sphereProductAmbientOpen D).isOpen
    (sphereProductInclusion_contMDiff D) (contMDiffOn_sphereProductNormalize D)

end JainFirst.Floer.V4
