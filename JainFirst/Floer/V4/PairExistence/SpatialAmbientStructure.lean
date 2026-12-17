module

public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import TauCeti.Geometry.Manifold.VectorField.Regularity
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Extend the native complex family to a real ambient linear operator

Normalize the ambient point to the embedded target, apply the
differential of normalization, act by the actual complex family,
and read its output through the actual inclusion derivative.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

section AmbientExtension

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  (i : M → A) (normalize : A → M)

local notation "Iₐ" => 𝓘(ℝ, A)
local notation "TimeAmbient" => (ℝ × A)

variable (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)

/-- The actual ambient extension, as a linear map in the physical tangent
coordinates on either side of the original structure. -/
def spatialAmbientStructure (q : TimeAmbient) : A →L[ℝ] A :=
  (mfderiv I Iₐ i (normalize q.2)).comp
    ((J.tangentEndomorphism (q.1, normalize q.2)).comp (mfderiv Iₐ I normalize q.2))

/-- Smoothness of the true ambient structure, with simultaneous dependence
on time and the ambient position. -/
theorem contDiffOn_spatialAmbientStructure [FiniteDimensional ℝ A] {U : Set A}
    (hU : IsOpen U) (hi : ContMDiff I Iₐ ∞ i)
    (hN : ContMDiffOn Iₐ I ∞ normalize U) :
    ContDiffOn ℝ ∞ (spatialAmbientStructure i normalize J) (univ ×ˢ U) := by
  let S : Set TimeAmbient := univ ×ˢ U
  apply contDiffOn_clm_apply.2
  intro w
  let v (y : A) : TangentBundle Iₐ A := ⟨y, w⟩
  have hv : ContMDiff Iₐ (Iₐ).tangent ∞ v :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const Iₐ w ∞
  have hNw : ContMDiffOn Iₐ I.tangent ∞
      (fun y : A ↦ (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M)) U := by
    have hd := (hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
      hv.contMDiffOn (fun y hy ↦ hy)
    refine hd.congr fun y hy ↦ ?_
    change (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M) =
      ⟨normalize y, mfderivWithin Iₐ I normalize U y w⟩
    rw [mfderivWithin_of_isOpen hU hy]
  have hp : MapsTo (Prod.snd : TimeAmbient → A) S U := fun _ hs ↦ hs.2
  have hproj : ContMDiffOn 𝓘(ℝ, TimeAmbient) Iₐ ∞ (Prod.snd : TimeAmbient → A) S :=
    contDiff_snd.contDiffOn.contMDiffOn
  have ht : ContMDiffOn 𝓘(ℝ, TimeAmbient) 𝓘(ℝ) ∞ (Prod.fst : TimeAmbient → ℝ) S :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hx : ContMDiffOn 𝓘(ℝ, TimeAmbient) I ∞ (fun q : TimeAmbient ↦ normalize q.2) S :=
    hN.comp hproj hp
  have hJ := J.contMDiff_tangentEndomorphism.comp_contMDiffOn (ht.prodMk hx)
  have hV := hNw.comp hproj hp
  have hW := hJ.clm_bundle_apply hV
  have hOut := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn hW
  apply hOut.contDiffOn.congr
  intro q hq
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2)
    (J.tangentEndomorphism (q.1, normalize q.2) (mfderiv Iₐ I normalize q.2 w))).symm

/-- On a physical tangent vector the ambient structure acts exactly as
the actual native family in the inclusion coordinates. -/
theorem spatialAmbientStructure_apply_inclusion {U : Set A} (hU : IsOpen U)
    (hi : ContMDiff I Iₐ ∞ i) (hN : ContMDiffOn Iₐ I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    spatialAmbientStructure i normalize J (t, i x) (mfderiv I Iₐ i x v) =
      mfderiv I Iₐ i x (J.tangentEndomorphism (t, x) v) := by
  have hx := hdom (mem_univ x)
  have hNd := ((hN _ hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hid := hi.mdifferentiableAt (x := x) (by simp)
  have hcomp := mfderiv_comp x hNd hid
  have hEq : normalize ∘ i = id := funext hleft
  rw [hEq, mfderiv_id] at hcomp
  have hD : (show E from mfderiv Iₐ I normalize (i x) (mfderiv I Iₐ i x v)) =
      (show E from v) := (DFunLike.congr_fun hcomp v).symm
  let L (p : M) (w : E) : A := mfderiv I Iₐ i p (J.tangentEndomorphism (t, p) w)
  change L (normalize (i x)) (mfderiv Iₐ I normalize (i x) (mfderiv I Iₐ i x v)) = L x v
  calc
    _ = L (normalize (i x)) (show E from v) := congrArg (L (normalize (i x))) hD
    _ = _ := congrArg (fun p ↦ L p (show E from v)) (hleft x)

end AmbientExtension

variable (D : Type) [Fintype D]

local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D

/-- The genuine ambient extension for the sphere product used by the
selected height pair, valid for any smooth time-dependent family. -/
def roundSpatialAmbientStructure
    (J : ContMDiffAlmostComplexStructureFamily Iₛ (D → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    (ℝ × Ambient) → (Ambient →L[ℝ] Ambient) :=
  spatialAmbientStructure (sphereProductInclusion D) (sphereProductNormalize D) J

theorem contDiffOn_roundSpatialAmbientStructure
    (J : ContMDiffAlmostComplexStructureFamily Iₛ (D → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    ContDiffOn ℝ ∞ (roundSpatialAmbientStructure D J)
      (univ ×ˢ (sphereProductAmbientOpen D : Set Ambient)) :=
  contDiffOn_spatialAmbientStructure _ _ J (sphereProductAmbientOpen D).isOpen
    (sphereProductInclusion_contMDiff D) (contMDiffOn_sphereProductNormalize D)

theorem roundSpatialAmbientStructure_apply_inclusion
    (J : ContMDiffAlmostComplexStructureFamily Iₛ (D → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (t : ℝ) (x : D → UnitSphere) (v : TangentSpace Iₛ x) :
    roundSpatialAmbientStructure D J (t, sphereProductInclusion D x)
        (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) x v) =
      mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) x
        (J.tangentEndomorphism (t, x) v) :=
  spatialAmbientStructure_apply_inclusion _ _ J (sphereProductAmbientOpen D).isOpen
    (sphereProductInclusion_contMDiff D) (contMDiffOn_sphereProductNormalize D)
    (fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x) (sphereProductNormalize_inclusion D) t x v

end JainFirst.Floer.V4
