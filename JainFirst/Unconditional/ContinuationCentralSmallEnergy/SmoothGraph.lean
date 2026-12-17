module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphEquation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-! Smooth graph structure for the genuine two-source-variable continuation
equation, with its Hamiltonian retained in the horizontal lift. -/

@[expose] public noncomputable section

open Bundle Function Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

variable (Jb : SmoothAlmostComplexStructure Ib R2)
  (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤)
  (X : ∀ p : R2 × M, TangentSpace I p.2)

def physicalConnection (p : R2 × M) : R2 →ₗ[ℝ] TangentSpace I p.2 :=
  (LinearMap.snd ℝ ℝ ℝ).smulRight (X p)

def physicalGraphEndomorphism (p : R2 × M) :
    TangentSpace Ig p →L[ℝ] TangentSpace Ig p :=
  let A : AlmostComplexStructure E := (J.freezeSmooth p.1).almostComplexStructureAt p.2
  let T : R2 →ₗ[ℝ] E := physicalConnection X p
  (graphStructure (Jb.almostComplexStructureAt p.1) A T).toLinearMap.toContinuousLinearMap

theorem physicalGraphEndomorphism_apply (p : R2 × M) (a : R2) (v : TangentSpace I p.2) :
    physicalGraphEndomorphism Jb J X p (a,v) =
      (Jb p.1 a, J.tangentEndomorphism p (v - a.2 • X p) + (Jb p.1 a).2 • X p) := by
  let A : AlmostComplexStructure E := (J.freezeSmooth p.1).almostComplexStructureAt p.2
  let T : R2 →ₗ[ℝ] E := physicalConnection X p
  change graphStructure (Jb.almostComplexStructureAt p.1) A T (a, v) = _
  rw [graphStructure_apply]
  change (Jb p.1 a, J.freezeSmooth p.1 p.2 (v - a.2 • X p) +
    (Jb p.1 a).2 • X p) = _
  rw [show J.freezeSmooth p.1 p.2 = J.tangentEndomorphism p by
    change ⇑((J.freezeSmooth p.1).toEndomorphism p.2) = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    rfl]

theorem physicalGraphEndomorphism_smooth
    (hX : ContMDiff Ig I.tangent ∞ (fun p : R2 × M ↦ TotalSpace.mk' E p.2 (X p))) :
    ContMDiff Ig ((Ig).prod 𝓘(ℝ, (R2 × E) →L[ℝ] R2 × E)) ∞
      (fun p : R2 × M ↦ TotalSpace.mk' ((R2 × E) →L[ℝ] R2 × E) p
        (physicalGraphEndomorphism Jb J X p)) := by
  refine (TauCeti.contMDiff_hom_bundle_iff (IB := Ig) (F₁ := R2 × E) (F₂ := R2 × E) (physicalGraphEndomorphism Jb J X)).2 ?_
  let Tg := TangentBundle Ig (R2 × M)
  have hsplit := (contMDiff_equivTangentBundleProd :
    ContMDiff (Ig).tangent ((Ib).tangent.prod I.tangent) ∞
      (equivTangentBundleProd Ib R2 I M : Tg → TangentBundle Ib R2 × TangentBundle I M))
  have hp : ContMDiff (Ig).tangent Ig ∞ (Bundle.TotalSpace.proj : Tg → R2 × M) :=
    contMDiff_proj (TangentSpace Ig)
  have hleft := Jb.contMDiff_apply hsplit.fst
  have htime : ContMDiff Ib 𝓘(ℝ, ℝ) ∞ (Prod.snd : R2 → ℝ) :=
    contDiff_snd.contMDiff
  have ha : ContMDiff (Ig).tangent 𝓘(ℝ, ℝ) ∞ (fun q : Tg ↦ q.2.1.2) :=
    htime.comp ((contMDiff_snd_tangentBundle_modelSpace R2 Ib (n := ∞)).comp hsplit.fst)
  have hb : ContMDiff (Ig).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : Tg ↦ (Jb q.1.1 q.2.1).2) :=
    htime.comp ((contMDiff_snd_tangentBundle_modelSpace R2 Ib (n := ∞)).comp hleft)
  have hx := hX.comp hp
  have hshift := ha.neg.smul_totalSpace hx
  have hv := hsplit.snd.add_sectionAlong hshift
  have hjv := (J.contMDiff_tangentEndomorphism.comp hp).clm_bundle_apply hv
  have hnew := hjv.add_sectionAlong (hb.smul_totalSpace hx)
  refine (contMDiff_equivTangentBundleProd_symm.comp (hleft.prodMk hnew)).congr ?_
  intro q
  symm
  change TotalSpace.mk' (R2 × E) q.1 ((Jb q.1.1 q.2.1,
    J.tangentEndomorphism q.1 (q.2.2 + (-q.2.1.2) • (show E from X q.1)) +
      (Jb q.1.1 q.2.1).2 • X q.1) : TangentSpace Ig q.1) =
    TotalSpace.mk' (R2 × E) q.1 (physicalGraphEndomorphism Jb J X q.1 q.2)
  have h := physicalGraphEndomorphism_apply Jb J X q.1 q.2.1 q.2.2
  rw [show (physicalGraphEndomorphism Jb J X q.1) q.2 =
    (Jb q.1.1 q.2.1, J.tangentEndomorphism q.1 (q.2.2 - q.2.1.2 • (show E from X q.1)) +
      (Jb q.1.1 q.2.1).2 • X q.1) from h, neg_smul, ← sub_eq_add_neg]

/-- The inhomogeneous continuation equation is represented by a smooth
target structure on the physical source graph. -/
def physicalGraphACS
    (hX : ContMDiff Ig I.tangent ∞ (fun p : R2 × M ↦ TotalSpace.mk' E p.2 (X p))) :
    SmoothAlmostComplexStructure Ig (R2 × M) where
  toEndomorphism := ⟨physicalGraphEndomorphism Jb J X, physicalGraphEndomorphism_smooth Jb J X hX⟩
  square_neg p := by
    ext v : 1
    let A : AlmostComplexStructure E := (J.freezeSmooth p.1).almostComplexStructureAt p.2
    let T : R2 →ₗ[ℝ] E := physicalConnection X p
    exact (graphStructure (Jb.almostComplexStructureAt p.1) A T).apply_apply v

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalGraphACS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalGraphACS
