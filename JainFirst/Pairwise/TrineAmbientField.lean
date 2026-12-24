module

public import JainFirst.Pairwise.TrineAmbientDescent
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-! The descended field is smooth as an actual ambient tangent-endomorphism
section on its open image. This supplies the native regularity required by
the existing compatible-extension theorem. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti Bundle Filter Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "E₃" => EuclideanSpace ℝ (Fin 2) ×
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

open Classical in
/-- A total field carrying the constructed local structure on its actual
open image; its exterior values are only a background for extension. -/
def fullLocalField (J₀ : SmoothAlmostComplexStructure I₃ TrineProduct)
    (y : TrineProduct) : AlmostComplexStructure (TangentSpace I₃ y) :=
  if hy : y ∈ fullTarget then fullTargetJ.almostComplexStructureAt ⟨y,hy⟩
  else J₀.almostComplexStructureAt y

theorem fullLocalField_of_mem (J₀ : SmoothAlmostComplexStructure I₃ TrineProduct)
    {y : TrineProduct} (hy : y ∈ fullTarget) :
    fullLocalField J₀ y=fullTargetJ.almostComplexStructureAt ⟨y,hy⟩ :=
  dite_eq_left hy

theorem fullLocalField_transport (J₀ : SmoothAlmostComplexStructure I₃ TrineProduct)
    (z : ambientDomain) (v : TangentSpace IS z) :
    fullLocalField J₀ (ambientMap z) (mfderiv IS I₃ ambientMap z v)=
      mfderiv IS I₃ ambientMap z (fullSourceJ z v) := by
  rw [fullLocalField_of_mem J₀ (Set.mem_range_self z),
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  change fullTargetJ (fullCover z) (mfderiv IS I₃ ambientMap z v)=_
  have hh := fullTargetJ_transport z v
  simp only [fullCover_derivative] at hh
  exact hh.trans (congrArg (mfderiv IS I₃ ambientMap z) (fullSourceJ_apply z v).symm)

/-- The constructed field is smooth as an actual ambient tangent-endomorphism
section on its open domain, not merely in a chosen model-space trivialization. -/
theorem contMDiffOn_fullLocalField (J₀ : SmoothAlmostComplexStructure I₃ TrineProduct) :
    ContMDiffOn I₃ ((I₃).prod 𝓘(ℝ,E₃ →L[ℝ] E₃)) ∞
      (fun y ↦ TotalSpace.mk' (E₃ →L[ℝ] E₃)
        (E := fun y : TrineProduct ↦ TangentSpace I₃ y →L[ℝ] TangentSpace I₃ y)
        y (LinearMap.toContinuousLinearMap (fullLocalField J₀ y).toLinearMap)) fullTarget := by
  rintro y ⟨z,rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (TauCeti.contMDiffAt_hom_bundle_iff _ _).mpr
  intro v
  let w : TangentBundle I₃ TrineProduct := ⟨ambientMap z,v⟩
  let hq := ambientMap_localDiffeomorph z
  let s := hq.localInverse
  have hs : ContMDiffAt I₃ IS ∞ s (ambientMap z) := hq.contMDiffAt_localInverse
  have hTs : ContMDiffAt (I₃).tangent (IS).tangent ∞ (tangentMap I₃ IS s) w :=
    hs.contMDiffAt_tangentMap (by simp)
  have hA : ContMDiff (IS).tangent (IS).tangent ∞
      (fun p : TangentBundle IS ambientDomain ↦
        TotalSpace.mk' Space p.proj (fullSourceJ p.proj p.2)) :=
    (fullSourceJ.toEndomorphism.contMDiff.comp
      (contMDiff_proj (TangentSpace IS))).clm_bundle_apply contMDiff_id
  have hC := (contMDiff_ambientMap.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp w
    ((hA _).comp w hTs)
  refine hC.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p : TangentBundle I₃ TrineProduct in 𝓝 w,
      p.proj ∈ hq.localInverse.source :=
    (FiberBundle.continuous_proj E₃ (TangentSpace I₃)).continuousAt.preimage_mem_nhds
      (hq.localInverse_open_source.mem_nhds hq.localInverse_mem_source)
  filter_upwards [hev] with p hp
  have hqs : ambientMap (s p.proj)=p.proj := hq.localInverse_right_inv hp
  have hchain : @Eq E₃ (mfderiv IS I₃ ambientMap (s p.proj)
      (mfderiv I₃ IS s p.proj p.2)) p.2 := by
    have hid : ambientMap ∘ s =ᶠ[𝓝 p.proj] id :=
      eventuallyEq_of_mem (hq.localInverse_open_source.mem_nhds hp)
        hq.localInverse_eqOn_right
    have hsz : MDifferentiableAt I₃ IS s p.proj :=
      (hq.contMDiffOn_localInverse.contMDiffAt
        (hq.localInverse_open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply p.proj
      (contMDiff_ambientMap.mdifferentiableAt (by simp)) hsz p.2
    rw [hid.mfderiv_eq,mfderiv_id] at h
    exact h.symm
  have key (a : ambientDomain) (b : TangentSpace IS a)
      (ha : ambientMap a=p.proj) (hb : @Eq E₃ (mfderiv IS I₃ ambientMap a b) p.2) :
      (⟨p.proj,fullLocalField J₀ p.proj p.2⟩ : TangentBundle I₃ TrineProduct)=
      ⟨ambientMap a,mfderiv IS I₃ ambientMap a (fullSourceJ a b)⟩ := by
    cases p with | mk x V =>
      dsimp at ha hb ⊢
      subst x
      rw [← hb,fullLocalField_transport]
  exact key (s p.proj) _ hqs hchain

theorem fullLocalField_compatible (J₀ : SmoothAlmostComplexStructure I₃ TrineProduct)
    (hJ₀ : trineProductForm.Compatible J₀) (y : TrineProduct) (hy : y ∈ fullTarget) :
    (hJ₀.isNondegenerate.symplecticFormAt y).Compatible (fullLocalField J₀ y) := by
  rw [fullLocalField_of_mem J₀ hy]
  have he : (hJ₀.isNondegenerate.symplecticFormAt y : SymplecticForm E₃)=
      fullTargetJ_compatible.isNondegenerate.symplecticFormAt ⟨y,hy⟩ := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext₂
    intro v w
    exact (hJ₀.isNondegenerate.symplecticFormAt_apply y v w).trans
      ((fullTargetForm_eval ⟨y,hy⟩ v w).symm.trans
        (fullTargetJ_compatible.isNondegenerate.symplecticFormAt_apply ⟨y,hy⟩ v w).symm)
  rw [he]
  exact fullTargetJ_compatible.compatibleAt ⟨y,hy⟩

end JainFirst.Pairwise.TrineAmbient
