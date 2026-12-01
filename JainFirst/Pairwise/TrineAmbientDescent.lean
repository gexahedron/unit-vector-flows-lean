module

public import JainFirst.Pairwise.TrineAmbientDeck

/-! One smooth compatible structure on the full actual open image of the
trine angular map, constructed by the existing local-diffeomorphism descent.
Every short angular-chart structure is its restriction. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "E₃" => EuclideanSpace ℝ (Fin 2) ×
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual full image is open; it contains the whole clean circle. -/
def fullTarget : Opens TrineProduct :=
  ⟨Set.range ambientMap, ambientMap_localDiffeomorph.isOpen_range⟩

/-- The actual angular map with codomain its full open image. -/
def fullCover (z : ambientDomain) : fullTarget := ⟨ambientMap z,Set.mem_range_self z⟩

@[simp] theorem fullCover_coe (z : ambientDomain) :
    (fullCover z : TrineProduct)=ambientMap z := rfl

theorem fullCover_surjective : Function.Surjective fullCover := by
  rintro ⟨y,z,rfl⟩
  exact ⟨z,rfl⟩

theorem contMDiff_fullCover : ContMDiff IS I₃ ∞ fullCover :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_ambientMap

theorem fullCover_localDiffeomorph : IsLocalDiffeomorph IS I₃ ∞ fullCover := by
  intro z
  exact (ambientMap_localDiffeomorph z).of_comp_left
    (isLocalDiffeomorph_subtype_val (I := I₃) (n := ∞) (fullCover z))
    (contMDiff_fullCover.continuous.continuousAt)

theorem fullCover_derivative (z : ambientDomain) (v : TangentSpace IS z) :
    mfderiv IS I₃ fullCover z v=mfderiv IS I₃ ambientMap z v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply]
  rfl

theorem fullCover_respects (z w : ambientDomain)
    (v : TangentSpace IS z) (v' : TangentSpace IS w)
    (h : fullCover z=fullCover w)
    (hv : mfderiv IS I₃ fullCover z v=mfderiv IS I₃ fullCover w v') :
    mfderiv IS I₃ fullCover z (fullSourceJ z v)=
      mfderiv IS I₃ fullCover w (fullSourceJ w v') := by
  simp only [fullCover_derivative] at hv ⊢
  exact fullSourceJ_respects_fibres v v' (congrArg Subtype.val h) hv

/-- The constructed smooth compatible field on the actual full circle
neighbourhood. No angular-overlap certificate is an input. -/
def fullTargetJ : SmoothAlmostComplexStructure I₃ fullTarget :=
  SmoothAlmostComplexStructure.descend fullCover_localDiffeomorph fullCover_surjective
    fullSourceJ (fun {_ _} v v' h hv ↦ fullCover_respects _ _ v v' h hv)

theorem fullTargetJ_transport (z : ambientDomain) (v : TangentSpace IS z) :
    fullTargetJ (fullCover z) (mfderiv IS I₃ fullCover z v)=
      mfderiv IS I₃ fullCover z (fullLinearJ v) := by
  simpa only [fullTargetJ,fullSourceJ_apply] using SmoothAlmostComplexStructure.descend_apply_mfderiv
    fullCover_localDiffeomorph fullCover_surjective fullSourceJ
      (fun {_ _} a b h hv ↦ fullCover_respects _ _ a b h hv) z v

def fullTargetForm : SmoothTwoForm I₃ fullTarget :=
  SmoothForm.mpullback (Subtype.val : fullTarget → TrineProduct)
    contMDiff_subtype_val trineProductForm

theorem fullTargetForm_eval (y : fullTarget) (v w : TangentSpace I₃ y) :
    fullTargetForm.eval₂ y v w=trineProductForm.eval₂ y.val v w := by
  rw [fullTargetForm,SmoothForm.eval₂_mpullback]
  simp only [Manifold.mfderiv_subtype_val,ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]

theorem fullCover_area (z : ambientDomain) (v w : TangentSpace IS z) :
    fullTargetForm.eval₂ (fullCover z) (mfderiv IS I₃ fullCover z v)
      (mfderiv IS I₃ fullCover z w)=area v w := by
  rw [fullTargetForm_eval,fullCover_coe,fullCover_derivative,fullCover_derivative]
  exact ambientMap_area z v w

theorem fullTargetJ_compatible : fullTargetForm.Compatible fullTargetJ := by
  constructor
  · rw [SmoothTwoForm.invariant_iff]
    intro y v w
    obtain ⟨z,rfl⟩ := fullCover_surjective y
    obtain ⟨a,rfl⟩ := (fullCover_localDiffeomorph z).isInvertible_mfderiv (by simp) |>.surjective v
    obtain ⟨b,rfl⟩ := (fullCover_localDiffeomorph z).isInvertible_mfderiv (by simp) |>.surjective w
    rw [fullTargetJ_transport,fullTargetJ_transport,fullCover_area,fullCover_area]
    exact fullLinearJ_invariant a b
  · rw [SmoothTwoForm.tames_iff]
    intro y w hw
    obtain ⟨z,rfl⟩ := fullCover_surjective y
    obtain ⟨v,rfl⟩ := (fullCover_localDiffeomorph z).isInvertible_mfderiv (by simp) |>.surjective w
    have hv : v ≠ 0 := by intro h; exact hw (by rw [h,map_zero])
    rw [fullTargetJ_transport,fullCover_area]
    exact fullLinearJ_positive v hv

/-- Every branch target includes canonically in the one native full target. -/
def pairToFull (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (y : pairTarget lo hi hlen) : fullTarget :=
  ⟨y.val,by
    obtain ⟨z,hz⟩ := (pairEquiv lo hi hlen).surjective y
    refine ⟨z.val,?_⟩
    exact (pairEquiv_apply_coe lo hi hlen z).symm.trans (congrArg Subtype.val hz)⟩

/-- Exact agreement with every formerly separate angular-chart structure. -/
theorem fullTargetJ_eq_pairTargetJ (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (y : pairTarget lo hi hlen) (w : TangentSpace I₃ y) :
    fullTargetJ (pairToFull lo hi hlen y) w=pairTargetJ lo hi hlen y w := by
  obtain ⟨z,rfl⟩ := (pairEquiv lo hi hlen).surjective y
  simp only [Diffeomorph.coe_toEquiv] at *
  obtain ⟨v,rfl⟩ := ((pairEquiv lo hi hlen).isInvertible_mfderiv (by simp)).surjective w
  have he : pairToFull lo hi hlen (pairEquiv lo hi hlen z)=fullCover z.val :=
    Subtype.ext (pairEquiv_apply_coe lo hi hlen z)
  have hj (y y' : fullTarget) (h : y=y') (w : E₃) :
      fullTargetJ y w=fullTargetJ y' w := by
    subst y'
    rfl
  have hf := fullTargetJ_transport z.val v
  have hp := pairTargetJ_transport lo hi hlen z v
  simp only [fullCover_derivative] at hf
  simp only [pairEquiv_derivative] at hp
  exact (hj _ _ he _).trans (by
    rw [pairEquiv_derivative]
    exact hf.trans hp.symm)

end JainFirst.Pairwise.TrineAmbient
