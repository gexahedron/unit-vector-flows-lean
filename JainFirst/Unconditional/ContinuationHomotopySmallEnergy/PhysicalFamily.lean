module

public import JainFirst.Pairwise.NativeRelativeContinuationCompactCore
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PhysicalGraphEquation
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# Joint smoothness of the original physical graph family

The real parameter is frozen only when reading a solution. Its original
Hamiltonian remains in the graph connection. The following construction
derives the smooth family of graph structures from the joint smoothness of
the actual continuation data, rather than assuming uniform local charts.
-/

@[expose] public noncomputable section

open Bundle Function Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Pairwise.NativeRelativeContinuation ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "Ia" => 𝓘(ℝ, ℝ)

/-- Joint smoothness of the actual longitudinal Hamiltonian vector field. -/
theorem physicalFamily_vectorField_smooth (hf : form.IsNondegenerate)
    (F : SmoothFamily form) :
    ContMDiff (((Ia).prod Ib).prod I) I.tangent ∞
      (fun p : (ℝ × R2) × M ↦ TotalSpace.mk' E p.2
        (form.hamiltonianVectorField
          (fun x ↦ (F.data p.1.1).hamiltonian (p.1.2, x)) p.2)) := by
  have hHam : ContMDiff (((Ia).prod Ib).prod I) 𝓘(ℝ) (∞ + 1)
      (Function.uncurry (fun p : ℝ × R2 ↦ fun x : M ↦
        (F.data p.1).hamiltonian (p.2, x))) := by
    have h : ContMDiff (((Ia).prod Ib).prod I) 𝓘(ℝ) (∞ + 1)
        (fun q : (ℝ × R2) × M ↦
          (F.data q.1.1).hamiltonian (q.1.2, q.2)) :=
      F.jointSmooth_hamiltonian.of_le (by simp)
    exact h.congr (fun _ ↦ rfl)
  exact hf.contMDiff_hamiltonianVectorField_uncurry (J := (Ia).prod Ib) (n := ∞)
    (by simp) hHam

/-- The graph endomorphisms are jointly smooth in the real parameter and
the entire original graph point, including the moving source coordinates. -/
theorem physicalFamily_jointSmooth (hf : form.IsNondegenerate)
    (F : SmoothFamily form) :
    ContMDiff ((Ia).prod Ig) ((Ig).prod 𝓘(ℝ, (R2 × E) →L[ℝ] (R2 × E))) ∞
      (fun p : ℝ × (R2 × M) ↦ TotalSpace.mk' ((R2 × E) →L[ℝ] (R2 × E))
        (E := fun x : R2 × M ↦ TangentSpace Ig x →L[ℝ] TangentSpace Ig x)
        p.2 ((continuationPhysicalGraphACS hf (F.data p.1)).toEndomorphism p.2)) := by
  refine (TauCeti.contMDiff_hom_bundle_prod_iff
    (IB := Ig) (IP := Ia) (F₁ := R2 × E) (F₂ := R2 × E) _).2 ?_
  let T := ℝ × TangentBundle Ig (R2 × M)
  let It := (Ia).prod (Ig).tangent
  have hproj : ContMDiff It Ig ∞
      (fun q : T ↦ q.2.1) :=
    (contMDiff_proj (TangentSpace Ig)).comp contMDiff_snd
  have hsplit := (contMDiff_equivTangentBundleProd :
    ContMDiff (Ig).tangent ((Ib).tangent.prod I.tangent) ∞
      (equivTangentBundleProd Ib R2 I M)).comp
        (contMDiff_snd : ContMDiff It (Ig).tangent ∞
          (Prod.snd : T → TangentBundle Ig (R2 × M)))
  have hp : ContMDiff It (((Ia).prod Ib).prod I) ∞
      (fun q : T ↦ ((q.1, q.2.1.1), q.2.1.2)) :=
    ((contMDiff_fst.prodMk (contMDiff_fst.comp hproj)).prodMk
      (contMDiff_snd.comp hproj))
  have hx := (physicalFamily_vectorField_smooth hf F).comp hp
  have hJ := F.jointSmooth_structure.comp hp
  let Jb := (AlmostComplexStructure.product ℝ).constSmooth
  have hleft := Jb.contMDiff_apply hsplit.fst
  have htime : ContMDiff Ib Ia ∞ (Prod.snd : R2 → ℝ) :=
    contDiff_snd.contMDiff
  have ha : ContMDiff It Ia ∞ (fun q : T ↦ q.2.2.1.2) :=
    htime.comp ((contMDiff_snd_tangentBundle_modelSpace R2 Ib (n := ∞)).comp hsplit.fst)
  have hb : ContMDiff It Ia ∞
      (fun q : T ↦ (Jb q.2.1.1 q.2.2.1).2) :=
    htime.comp ((contMDiff_snd_tangentBundle_modelSpace R2 Ib (n := ∞)).comp hleft)
  have hshift := ha.neg.smul_totalSpace hx
  have hv := hsplit.snd.add_sectionAlong hshift
  have hjv := hJ.clm_bundle_apply hv
  have hnew := hjv.add_sectionAlong (hb.smul_totalSpace hx)
  refine (contMDiff_equivTangentBundleProd_symm.comp (hleft.prodMk hnew)).congr ?_
  intro q
  symm
  change TotalSpace.mk' (R2 × E) q.2.1
      ((Jb q.2.1.1 q.2.2.1,
        (F.data q.1).complexStructure.tangentEndomorphism q.2.1
          (q.2.2.2 + (-q.2.2.1.2) • (show E from
            form.hamiltonianVectorField (fun x ↦ (F.data q.1).hamiltonian (q.2.1.1,x)) q.2.1.2)) +
        (Jb q.2.1.1 q.2.2.1).2 •
          form.hamiltonianVectorField (fun x ↦ (F.data q.1).hamiltonian (q.2.1.1,x)) q.2.1.2) :
            TangentSpace Ig q.2.1) =
    TotalSpace.mk' (R2 × E) q.2.1
      (physicalGraphEndomorphism Jb (F.data q.1).complexStructure
        (fun p ↦ form.hamiltonianVectorField
          (fun x ↦ (F.data q.1).hamiltonian (p.1, x)) p.2) q.2.1 q.2.2)
  have h := physicalGraphEndomorphism_apply Jb (F.data q.1).complexStructure
    (fun p ↦ form.hamiltonianVectorField
      (fun x ↦ (F.data q.1).hamiltonian (p.1, x)) p.2)
    q.2.1 q.2.2.1 q.2.2.2
  rw [show (physicalGraphEndomorphism Jb (F.data q.1).complexStructure
      (fun p ↦ form.hamiltonianVectorField
        (fun x ↦ (F.data q.1).hamiltonian (p.1, x)) p.2) q.2.1) q.2.2 =
      (Jb q.2.1.1 q.2.2.1,
        (F.data q.1).complexStructure.tangentEndomorphism q.2.1
          (q.2.2.2 - q.2.2.1.2 • (show E from
            form.hamiltonianVectorField (fun x ↦ (F.data q.1).hamiltonian (q.2.1.1, x)) q.2.1.2)) +
        (Jb q.2.1.1 q.2.2.1).2 •
          form.hamiltonianVectorField (fun x ↦ (F.data q.1).hamiltonian (q.2.1.1, x)) q.2.1.2)
      from h, neg_smul, ← sub_eq_add_neg]

/-- The original real family, extended constantly in an auxiliary imaginary
parameter, in the exact interface consumed by the compact-family estimate. -/
def physicalGraphFamily (hf : form.IsNondegenerate) (F : SmoothFamily form) :
    ContMDiffAlmostComplexStructureFamily Ig (R2 × M) Ib R2 ⊤ :=
  ContMDiffAlmostComplexStructureFamily.ofContMDiff
    (fun p ↦ (continuationPhysicalGraphACS hf (F.data p.1.1)).toEndomorphism p.2)
    ((physicalFamily_jointSmooth hf F).comp
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (by
      intro p v
      exact (continuationPhysicalGraphACS hf (F.data p.1.1)).apply_apply p.2 v)

theorem physicalGraphFamily_apply (hf : form.IsNondegenerate) (F : SmoothFamily form)
    (p : R2 × (R2 × M)) (v : TangentSpace Ig p.2) :
    (physicalGraphFamily hf F).tangentEndomorphism p v =
      continuationPhysicalGraphACS hf (F.data p.1.1) p.2 v := by
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
  change ((physicalGraphFamily hf F).toEndomorphism p) v = _
  rw [show (physicalGraphFamily hf F).toEndomorphism p =
      (continuationPhysicalGraphACS hf (F.data p.1.1)).toEndomorphism p.2 from
    ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ p]
  rfl

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
